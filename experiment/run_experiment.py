"""Офлайн-експеримент: порівняння способів вибору підказки.

Запуск:  python3 experiment/run_experiment.py [--labels author|expert]

1. Будує точки зупинки: префікси еталонних доведень 5 задач у двох стратегіях.
2. Для кожної точки Lean (команда recommend) повертає допустимі кроки.
3. Записує experiment/labels.csv: усі пари «точка × профіль × крок» з попередньою розміткою
   автора (колонка author) і порожньою колонкою expert для викладача.
4. Рахує Precision@1, Hit@3 і MRR для чотирьох способів вибору та записує experiment/results.json.

Попередня розмітка автора (правила R1–R3 нижче) потрібна, щоб перевірити методику.
Остаточні результати — після заповнення колонки expert викладачем.
"""
import csv
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "service"))
import server  # noqa: E402

PROOFS = {
    "odd_add_odd": {
        "definition": ["obtain ⟨k, hk⟩ := ha", "obtain ⟨m, hm⟩ := hb", "refine ⟨k + m + 1, ?_⟩", "omega"],
        "modular": ["have ha2 : a % 2 = 1 := by omega", "have hb2 : b % 2 = 1 := by omega",
                    "refine ⟨(a + b) / 2, ?_⟩", "omega"]},
    "even_add_even": {
        "definition": ["obtain ⟨k, hk⟩ := ha", "obtain ⟨m, hm⟩ := hb", "refine ⟨k + m, ?_⟩", "omega"],
        "modular": ["have ha2 : a % 2 = 0 := by omega", "have hb2 : b % 2 = 0 := by omega",
                    "refine ⟨(a + b) / 2, ?_⟩", "omega"]},
    "odd_add_even": {
        "definition": ["obtain ⟨k, hk⟩ := ha", "obtain ⟨m, hm⟩ := hb", "refine ⟨k + m, ?_⟩", "omega"],
        "modular": ["have ha2 : a % 2 = 1 := by omega", "have hb2 : b % 2 = 0 := by omega",
                    "refine ⟨(a + b - 1) / 2, ?_⟩", "omega"]},
    "odd_sub_odd": {
        "definition": ["obtain ⟨k, hk⟩ := ha", "obtain ⟨m, hm⟩ := hb", "refine ⟨k - m, ?_⟩", "omega"],
        "modular": ["have ha2 : a % 2 = 1 := by omega", "have hb2 : b % 2 = 1 := by omega",
                    "refine ⟨(a - b) / 2, ?_⟩", "omega"]},
    "three_odd_add_one": {
        "definition": ["obtain ⟨k, hk⟩ := ha", "refine ⟨3 * k + 2, ?_⟩", "omega"],
        "modular": ["have ha2 : a % 2 = 1 := by omega", "refine ⟨(3 * a + 1) / 2, ?_⟩", "omega"]},
}
PROFILES = {
    "P0_novice": [],
    "P1_definition": ["definition"],
    "P2_def_mod": ["definition", "modular"],
    "P3_all": ["definition", "modular", "automation"],
}
ALL = ["definition", "modular", "automation"]


def states():
    """Точки зупинки: (id, задача, стратегія студента, рядки доведення)."""
    out = []
    for task, proofs in PROOFS.items():
        out.append((f"{task}/start", task, "none", []))
        for strat, steps in proofs.items():
            for i in range(1, len(steps)):
                out.append((f"{task}/{strat}/{i}", task, strat, steps[:i]))
    return out


def author_label(c, strategy, known, cands):
    """Попередня розмітка автора за педагогічними правилами.
    R1 неперервність: крок продовжує стратегію студента (або стратегія ще не обрана).
    R2 крок не «робить усе за студента» неопанованим автоматичним методом.
    R3 крок спирається на опанований метод; якщо такого кроку немає — доречний будь-який крок за R1–R2
       (система спершу поставить контрольне питання)."""
    def r12(x):
        r1 = strategy == "none" or x["strategy"] in (strategy, "any")
        r2 = not (x["id"] == "auto_close" and "automation" not in known)
        return r1 and r2
    if not r12(c):
        return 0
    if c["method"] in known or c["id"] == "finish_omega":
        return 1
    return 0 if any(r12(x) and (x["method"] in known) for x in cands) else 1


def metrics(ranked_ids, good):
    if not good:
        return None
    p1 = 1.0 if ranked_ids and ranked_ids[0] in good else 0.0
    hit3 = 1.0 if any(i in good for i in ranked_ids[:3]) else 0.0
    rr = next((1.0 / (k + 1) for k, i in enumerate(ranked_ids) if i in good), 0.0)
    return p1, hit3, rr


def random_metrics(ids, good):
    n, a = len(ids), len([i for i in ids if i in good])
    if not good or n == 0:
        return None
    p1 = a / n
    k = min(3, n)
    hit3 = 1 - math.comb(n - a, k) / math.comb(n, k)
    rr = sum((a / n) * math.prod((n - a - j) / (n - j) for j in range(r)) / (r + 1) for r in range(n - a + 1))
    return p1, hit3, rr


def main():
    use = "expert" if "--labels" in sys.argv and sys.argv[sys.argv.index("--labels") + 1] == "expert" else "author"
    out_dir = ROOT / "experiment"
    labels_path = out_dir / "labels.csv"
    expert = {}
    if labels_path.exists():
        with labels_path.open(encoding="utf-8") as f:
            for row in csv.DictReader(f):
                if row.get("expert", "").strip() in ("0", "1"):
                    expert[(row["state"], row["profile"], row["candidate"])] = int(row["expert"])
    rows, scores = [], {m: [] for m in ("random", "kb_order", "no_profile", "full")}
    for sid, task, strat, lines in states():
        base, _ = server.lean_recommend(task, lines, ALL)
        cands = base["candidates"]
        kb_order = [c["id"] for c in sorted(cands, key=lambda c: c["order"])]
        no_profile = [c["id"] for c in cands]
        for pname, known in PROFILES.items():
            full_rec, _ = server.lean_recommend(task, lines, known)
            full = [c["id"] for c in full_rec["candidates"]]
            good = set()
            for c in cands:
                a = author_label(c, strat, known, cands)
                e = expert.get((sid, pname, c["id"]))
                rows.append({"state": sid, "task": task, "strategy": strat, "step": len(lines), "profile": pname,
                             "candidate": c["id"], "method": c["method"], "cand_strategy": c["strategy"],
                             "closes": int(c["closes"]), "hint": c["hint"], "author": a,
                             "expert": "" if e is None else e})
                label = e if use == "expert" else a
                if label == 1:
                    good.add(c["id"])
            if use == "expert" and not any((sid, pname, c["id"]) in expert for c in cands):
                continue
            for name, ranked in (("kb_order", kb_order), ("no_profile", no_profile), ("full", full)):
                m = metrics(ranked, good)
                if m:
                    scores[name].append(m)
            m = random_metrics(no_profile, good)
            if m:
                scores["random"].append(m)
    with labels_path.open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    summary = {"labels": use, "states": len(states()), "profiles": len(PROFILES),
               "cases": len(scores["full"]), "methods": {}}
    for name, vals in scores.items():
        if vals:
            summary["methods"][name] = {k: round(sum(v[i] for v in vals) / len(vals), 3)
                                        for i, k in enumerate(("precision_at_1", "hit_at_3", "mrr"))}
    (out_dir / "results.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
