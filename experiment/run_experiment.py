"""Офлайн-експеримент (версія 2): оцінювання рекомендацій без залучення експертів.

Запуск:  python3 experiment/run_experiment.py            (потрібен зібраний Lean-проєкт)
         python3 experiment/run_experiment.py --labels expert   (якщо колонку expert заповнено)

Чому не лише «авторська розмітка». Правила попередньої розмітки автора збігаються з принципами
функції корисності, тому 100 % за нею — це перевірка узгодженості, а не ефективності. Незалежна
розмітка викладачем поки недоступна, тому основні результати отримано способами, які не залежать
від суб'єктивних міток і від функції ранжування:

 A. Об'єктивні метрики, де «правильна відповідь» задана даними, а не системою:
    A1 коректність і повнота: чи веде послідовне виконання рекомендацій до завершеного доведення
       (перевіряє Lean), скільки кроків це займає;
    A2 узгодженість зі стратегією: стратегія студента відома з еталонного доведення, з якого взято стан;
    A3 збіг з еталонним наступним кроком (next-step accuracy) — еталонні доведення записано до
       розроблення функції ранжування, вони є даними;
    A4 частка «готових розв'язків» (giveaway): крок, що закриває ціль автоматикою, для студента,
       який автоматики ще не опанував (порушує принцип «ефекту реверсу експертності»).
 B. Абляції: однакові фіксовані профілі для всіх студентів (перевірка внеску персоналізації)
    і чутливість до ваг функції корисності.
 C. Контрольна вибірка: 4 нові теореми, які не використовувалися під час розроблення.
 D. Імітаційне моделювання студентів з прихованим «справжнім» знанням методів для оцінки
    персоналізації форми допомоги (питання / підказка / міні-урок).
 E. Попередня авторська розмітка (для порівняння з версією 1) і бланк для сліпої розмітки
    (experiment/blind_sheet.csv): без балів і в перемішаному порядку — його можуть заповнити
    викладач або кілька незалежних оцінювачів (наприклад, одногрупники); scripts рахують каппу Коена.
"""
import csv
import itertools
import json
import math
import random
import statistics
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "service"))
import server  # noqa: E402

ALL = ["definition", "modular", "automation"]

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
    # ---- контрольна вибірка (не використовувалась під час розроблення) ----
    "three_a_add_b": {
        "definition": ["obtain ⟨k, hk⟩ := ha", "obtain ⟨m, hm⟩ := hb", "refine ⟨3 * k + m + 2, ?_⟩", "omega"],
        "modular": ["have ha2 : a % 2 = 1 := by omega", "have hb2 : b % 2 = 1 := by omega",
                    "refine ⟨(3 * a + b) / 2, ?_⟩", "omega"]},
    "even_sub_even": {
        "definition": ["obtain ⟨k, hk⟩ := ha", "obtain ⟨m, hm⟩ := hb", "refine ⟨k - m, ?_⟩", "omega"],
        "modular": ["have ha2 : a % 2 = 0 := by omega", "have hb2 : b % 2 = 0 := by omega",
                    "refine ⟨(a - b) / 2, ?_⟩", "omega"]},
    "odd_sub_even": {
        "definition": ["obtain ⟨k, hk⟩ := ha", "obtain ⟨m, hm⟩ := hb", "refine ⟨k - m, ?_⟩", "omega"],
        "modular": ["have ha2 : a % 2 = 1 := by omega", "have hb2 : b % 2 = 0 := by omega",
                    "refine ⟨(a - b - 1) / 2, ?_⟩", "omega"]},
    "odd_add_odd_add_odd": {
        "definition": ["obtain ⟨k, hk⟩ := ha", "obtain ⟨m, hm⟩ := hb", "obtain ⟨n, hn⟩ := hc",
                       "refine ⟨k + m + n + 1, ?_⟩", "omega"],
        "modular": ["have ha2 : a % 2 = 1 := by omega", "have hb2 : b % 2 = 1 := by omega",
                    "have hc2 : c % 2 = 1 := by omega", "refine ⟨(a + b + c - 1) / 2, ?_⟩", "omega"]},
}
HOLDOUT = set(server.HOLDOUT_TASKS)
PROFILES = {
    "P0_novice": [],
    "P1_definition": ["definition"],
    "P2_def_mod": ["definition", "modular"],
    "P3_all": ["definition", "modular", "automation"],
}
WEIGHTS_BASE = (3, 2, 1)
WEIGHT_SETS = [(3, 2, 1), (1, 1, 1), (1, 2, 3), (2, 3, 1), (1, 3, 2), (3, 1, 2), (2, 1, 1), (5, 2, 1),
               (3, 2, 0), (0, 2, 1), (3, 0, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]


# ---------------------------------------------------------------- Lean (пакетний запуск)

def batch_recommend(items, known=ALL):
    """items: список (задача, рядки). Один запуск Lean для всіх станів. Повертає звіти recommend."""
    src, marks = ["import LeanHints", "open Hints", ""], []
    for task, lines in items:
        src.append(f"example {server.TASKS[task][2]} := by")
        for ln in lines:
            src.append("  " + ln)
        marks.append(len(src) + 1)  # номер рядка з recommend (рядки Lean нумеруються з 1)
        src.append('  recommend "' + ",".join(known) + '"')
        src.append("  all_goals sorry")
        src.append("")
    old = server.LEAN_TIMEOUT
    server.LEAN_TIMEOUT = max(old, 600)
    try:
        msgs = server.run_lean("\n".join(src) + "\n")
    finally:
        server.LEAN_TIMEOUT = old
    errs = [m for m in msgs if m.get("severity") == "error" and not m.get("data", "").startswith("RECOMMEND_JSON")]
    if errs:
        raise RuntimeError(f"Помилка Lean у рядку {errs[0].get('pos')}: {errs[0].get('data')}")
    by_line = {}
    for m in msgs:
        d = m.get("data", "")
        if d.startswith("RECOMMEND_JSON:"):
            by_line[m["pos"]["line"]] = json.loads(d[len("RECOMMEND_JSON:"):])
    return [by_line[ln] for ln in marks]


# ---------------------------------------------------------------- модель ранжування (як у Lean)

def strategy_points(current, move_strategy):
    if move_strategy == current:
        return 10
    if current == "none" or move_strategy == "any":
        return 5
    return 0


def rank(rec, known, w=WEIGHTS_BASE):
    """Відтворення функції корисності Lean офлайн (для абляцій і аналізу чутливості)."""
    out = []
    for c in rec["candidates"]:
        k = c["method"] in known
        p = 0 if not k else (10 if c["closes"] else 5)
        score = w[0] * strategy_points(rec["strategy"], c["strategy"]) + w[1] * (10 if k else 0) + w[2] * p
        out.append((-score, c["level"], c["order"], c))
    out.sort(key=lambda t: t[:3])
    return [t[3] for t in out]


# ---------------------------------------------------------------- стани та еталони

def states():
    out = []
    for task, proofs in PROOFS.items():
        out.append({"id": f"{task}/start", "task": task, "strategy": "none", "lines": [], "ref_next": None})
        for strat, steps in proofs.items():
            for i in range(1, len(steps)):
                out.append({"id": f"{task}/{strat}/{i}", "task": task, "strategy": strat,
                            "lines": steps[:i], "ref_next": steps[i]})
    return out


def ref_category(line, strategy):
    """Категорія еталонного кроку: (вид, ціль). unfold і obtain для однієї умови — одна категорія."""
    if line.startswith("obtain"):
        return ("def_hyp", line.split(":=")[1].strip())
    if line.startswith("have") and "% 2" in line:
        return ("mod_hyp", "h" + line.split()[1][1:-1])  # have ha2 ... -> ha
    if line.startswith("refine"):
        return ("witness_" + strategy, "")
    if line.strip() == "omega":
        return ("finish", "")
    return ("other", line)


def cand_category(c):
    i = c["id"]
    if i.startswith("def_unfold_") or i.startswith("def_obtain_"):
        return ("def_hyp", i.split("_", 2)[2])
    if i.startswith("mod_") and i != "mod_witness":
        return ("mod_hyp", i[4:])
    if i == "def_witness":
        return ("witness_definition", "")
    if i == "mod_witness":
        return ("witness_modular", "")
    if i in ("finish_omega",):
        return ("finish", "")
    return (i, "")


def is_giveaway(c, true_known):
    return c["id"] == "auto_close" and "automation" not in true_known


# ---------------------------------------------------------------- авторська розмітка (версія 1)

def author_label(c, strategy, known, cands):
    def r12(x):
        r1 = strategy == "none" or x["strategy"] in (strategy, "any")
        r2 = not (x["id"] == "auto_close" and "automation" not in known)
        return r1 and r2
    if not r12(c):
        return 0
    if c["method"] in known or c["id"] == "finish_omega":
        return 1
    return 0 if any(r12(x) and (x["method"] in known) for x in cands) else 1


def rr_metrics(ranked_ids, good):
    p1 = 1.0 if ranked_ids and ranked_ids[0] in good else 0.0
    hit3 = 1.0 if any(i in good for i in ranked_ids[:3]) else 0.0
    rr = next((1.0 / (k + 1) for k, i in enumerate(ranked_ids) if i in good), 0.0)
    return p1, hit3, rr


def random_metrics(n, a):
    """Математичне сподівання метрик для випадкової перестановки n кандидатів, з яких a доречні.
    P(перший доречний на позиції i) = C(n-i, a-1) / C(n, a)."""
    p1 = a / n
    k = min(3, n)
    hit3 = 1 - math.comb(n - a, k) / math.comb(n, k)
    rr = sum(math.comb(n - i, a - 1) / math.comb(n, a) / i for i in range(1, n - a + 2))
    return p1, hit3, rr


def mean(xs):
    return round(statistics.mean(xs), 3) if xs else None


# ---------------------------------------------------------------- A1: шлях за рекомендаціями

def greedy_paths(tasks, known_sets, max_steps=10):
    """Студент щоразу виконує перший рекомендований крок. Чи завершується доведення і за скільки кроків."""
    active = {(t, name): [] for t in tasks for name in known_sets}
    result = {}
    for _ in range(max_steps + 1):
        if not active:
            break
        groups = {}
        for (t, name), lines in active.items():
            groups.setdefault(name, []).append((t, lines))
        nxt = {}
        for name, items in groups.items():
            recs = batch_recommend(items, known_sets[name])
            for (t, lines), rec in zip(items, recs):
                if rec.get("done"):
                    result[(t, name)] = {"solved": True, "steps": len(lines), "path": lines}
                elif rec.get("deadEnd") or not rec.get("candidates"):
                    result[(t, name)] = {"solved": False, "steps": len(lines), "path": lines}
                elif len(lines) >= max_steps:
                    result[(t, name)] = {"solved": False, "steps": len(lines), "path": lines}
                else:
                    best = rank(rec, known_sets[name])[0]
                    nxt[(t, name)] = lines + [best["tactic"]]
        active = nxt
    return result


# ---------------------------------------------------------------- D: імітаційне моделювання

def simulate(recs_by_state, policy, true_known, rng, init_belief=None, slip=0.1, guess=0.2,
             learn_material=0.4, learn_struggle=0.1, max_turns=40):
    """Імітований студент проходить стани доведення, щоразу просячи допомогу, доки не зробить крок.
    Справжнє знання методів (true_known) приховане від системи. Політики вибору ФОРМИ допомоги
    (крок для всіх обирається однаково — персоналізованим ранжуванням за поточними уявленнями):
      'full'            — модель BKT і правило (3.12): підказка / контрольне питання / міні-урок;
      'always_hint'     — без моделі студента: завжди одразу підказка;
      'always_question' — без пам'яті: перед кожною підказкою контрольне питання (як незмінний профіль «невідомо»).
    Показники: unusable — підказки методом, якого студент не знає (він не може зробити крок);
    redundant — питання й міні-уроки про те, що студент і так знає; turns — усього звернень."""
    true_known = set(true_known)
    p = {m: (server.BKT["p_init_mastered"] if init_belief and m in init_belief else server.BKT["p_init_unknown"])
         for m in ALL}
    st = {"turns": 0, "unusable": 0, "redundant": 0, "giveaways": 0}
    for rec in recs_by_state:
        done, pending = False, None
        while not done and st["turns"] < max_turns:
            st["turns"] += 1
            belief = set(ALL) if policy == "always_hint" else {m for m in ALL if server.state_of(p[m]) == "mastered"}
            best = rank(rec, belief)[0]
            m = best["method"]
            knows = m in true_known or best["id"] == "finish_omega"
            if policy == "full":
                form = {"mastered": "hint", "unknown": "question", "not_mastered": "material"}[server.state_of(p[m])]
            elif policy == "always_hint":
                form = "hint"
            else:
                form = pending or "question"
            pending = None
            if form == "hint":
                st["giveaways"] += is_giveaway(best, true_known)
                if knows:
                    done = True
                else:
                    st["unusable"] += 1
                    if rng.random() < learn_struggle:
                        true_known.add(m)
                    if policy == "full":
                        p[m] = server.bkt_update(p[m], False, "apply")
            elif form == "question":
                st["redundant"] += knows
                correct = rng.random() < ((1 - slip) if knows else guess)
                if policy == "full":
                    p[m] = server.bkt_update(p[m], correct, "answer")
                else:
                    pending = "hint" if correct else "material"
            else:  # material
                st["redundant"] += knows
                if not knows and rng.random() < learn_material:
                    true_known.add(m)
                if policy == "full":
                    p[m] = p[m] + (1 - p[m]) * server.BKT["learn_material"]
    return st


# ---------------------------------------------------------------- головна процедура

def main():
    use_expert = "--labels" in sys.argv and sys.argv[sys.argv.index("--labels") + 1] == "expert"
    out_dir = ROOT / "experiment"
    st = states()
    recs = batch_recommend([(s["task"], s["lines"]) for s in st])
    for s, r in zip(st, recs):
        s["rec"] = r

    # Перевірка: офлайн-ранжування збігається з Lean для всіх чотирьох профілів.
    for name, known in PROFILES.items():
        live = batch_recommend([(s["task"], s["lines"]) for s in st], known)
        for s, r in zip(st, live):
            if [c["id"] for c in r["candidates"]] != [c["id"] for c in rank(s["rec"], known)]:
                raise AssertionError(f"Офлайн-ранжування не збігається з Lean: {s['id']} {name}")

    # Політики ранжування: персоналізована + фіксовані профілі (абляція з рецензії) + базові.
    policies = {"personalized": None}
    for name, known in PROFILES.items():
        policies["fixed_" + name] = known

    def ranked_for(s, policy, true_known, w=WEIGHTS_BASE):
        known = true_known if policy == "personalized" else policies[policy]
        return rank(s["rec"], known, w)

    results = {"cases": {}, "A_objective": {}, "B_weights": {}, "D_simulation": {}, "E_author_labels": {}}
    for subset_name, subset in (("dev", [s for s in st if s["task"] not in HOLDOUT]),
                                ("holdout", [s for s in st if s["task"] in HOLDOUT])):
        results["cases"][subset_name] = {"states": len(subset), "cases": len(subset) * len(PROFILES)}
        res = {}
        for policy in policies:
            strat_ok, ref_hit, ref_rr, give, give_n = [], [], [], 0, 0
            for s in subset:
                for pname, true_known in PROFILES.items():
                    ranked = ranked_for(s, policy, true_known)
                    top = ranked[0]
                    strat_ok.append(s["strategy"] == "none" or top["strategy"] in (s["strategy"], "any"))
                    if s["ref_next"]:
                        cat = ref_category(s["ref_next"], s["strategy"])
                        pos = next((i for i, c in enumerate(ranked, 1) if cand_category(c) == cat), None)
                        ref_hit.append(pos == 1)
                        ref_rr.append(1 / pos if pos else 0)
                    if "automation" not in true_known:
                        give_n += 1
                        give += is_giveaway(top, true_known)
            res[policy] = {"strategy_consistency": mean(strat_ok), "ref_next_hit1": mean(ref_hit),
                           "ref_next_mrr": mean(ref_rr), "giveaway_rate": round(give / give_n, 3)}
        # випадковий вибір як нижня межа
        so, rh, gv, gvn = [], [], [], 0
        for s in subset:
            cands = s["rec"]["candidates"]
            n = len(cands)
            so.append(sum(s["strategy"] == "none" or c["strategy"] in (s["strategy"], "any") for c in cands) / n)
            if s["ref_next"]:
                cat = ref_category(s["ref_next"], s["strategy"])
                rh.append(sum(cand_category(c) == cat for c in cands) / n)
            gv.append(sum(c["id"] == "auto_close" for c in cands) / n)
        res["random"] = {"strategy_consistency": mean(so), "ref_next_hit1": mean(rh), "giveaway_rate": mean(gv)}
        results["A_objective"][subset_name] = res

    # A1: шлях за рекомендаціями (усі 9 задач), персоналізоване ранжування для кожного профілю.
    paths = greedy_paths(list(PROOFS), PROFILES)
    a1 = {}
    for pname in PROFILES:
        rows = [paths[(t, pname)] for t in PROOFS]
        a1[pname] = {"solved": sum(r["solved"] for r in rows), "tasks": len(rows),
                     "avg_steps": mean([r["steps"] for r in rows])}
    results["A1_paths"] = a1
    results["A1_examples"] = {t: {p: paths[(t, p)]["path"] for p in PROFILES} for t in ("odd_add_odd",)}

    # Компроміс, який не може забезпечити жоден однаковий для всіх профіль:
    # новачкам — без «готових розв'язків», досвідченим — найкоротший шлях.
    trade = {}
    for policy in policies:
        give, give_n = 0, 0
        for s in st:
            for pname, true_known in PROFILES.items():
                if "automation" in true_known:
                    continue
                give_n += 1
                give += is_giveaway(ranked_for(s, policy, true_known)[0], true_known)
        exp_prof = "P3_all" if policy == "personalized" else policy.replace("fixed_", "")
        nov_prof = "P0_novice" if policy == "personalized" else policy.replace("fixed_", "")
        trade[policy] = {"giveaway_rate_novices": round(give / give_n, 3),
                         "avg_steps_expert": a1[exp_prof]["avg_steps"],
                         "avg_steps_novice": a1[nov_prof]["avg_steps"]}
    results["A_tradeoff"] = trade

    # B: чутливість до ваг (усі стани, персоналізоване ранжування).
    for w in WEIGHT_SETS:
        strat_ok, ref_hit, give, give_n, auth = [], [], 0, 0, []
        for s in st:
            for pname, known in PROFILES.items():
                ranked = rank(s["rec"], known, w)
                top = ranked[0]
                strat_ok.append(s["strategy"] == "none" or top["strategy"] in (s["strategy"], "any"))
                if s["ref_next"]:
                    ref_hit.append(cand_category(top) == ref_category(s["ref_next"], s["strategy"]))
                if "automation" not in known:
                    give_n += 1; give += is_giveaway(top, known)
                good = {c["id"] for c in s["rec"]["candidates"] if author_label(c, s["strategy"], known, s["rec"]["candidates"])}
                auth.append(top["id"] in good)
        results["B_weights"]["%d-%d-%d" % w] = {"strategy_consistency": mean(strat_ok), "ref_next_hit1": mean(ref_hit),
                                               "giveaway_rate": round(give / give_n, 3), "author_p1": mean(auth)}

    # D: імітаційне моделювання (по 2000 студентів на кожну комбінацію).
    rng = random.Random(2026)
    episodes = []
    for task, proofs in PROOFS.items():
        start = next(x["rec"] for x in st if x["id"] == f"{task}/start")
        for strat in proofs:
            episodes.append([start] + [x["rec"] for x in st if x["task"] == task and x["strategy"] == strat])
    sim = {}
    for scenario in ("cold_start", "teacher_profile"):
        sim[scenario] = {}
        for pname, true_known in PROFILES.items():
            sim[scenario][pname] = {}
            for policy in ("full", "always_hint", "always_question"):
                agg = {"turns": [], "unusable": [], "redundant": [], "giveaways": []}
                for _ in range(2000):
                    ep = rng.choice(episodes)
                    init = true_known if scenario == "teacher_profile" else None
                    r = simulate(ep, policy, true_known, rng, init_belief=init)
                    for k in agg:
                        agg[k].append(r[k])
                sim[scenario][pname][policy] = {k: round(statistics.mean(v), 2) for k, v in agg.items()}
    results["D_simulation"] = sim
    results["D_episodes"] = len(episodes)

    # E: авторська розмітка (версія 1) з виправленим MRR для випадкового вибору.
    expert = {}
    labels_path = out_dir / "labels.csv"
    if labels_path.exists():
        with labels_path.open(encoding="utf-8") as f:
            for row in csv.DictReader(f):
                if row.get("expert", "").strip() in ("0", "1"):
                    expert[(row["state"], row["profile"], row["candidate"])] = int(row["expert"])
    rows, blind = [], []
    scores = {k: [] for k in ["random", "kb_order", "no_profile"] + list(policies)}
    for s in st:
        if s["task"] in HOLDOUT:
            continue
        cands = s["rec"]["candidates"]
        for pname, known in PROFILES.items():
            good = set()
            for c in cands:
                a = author_label(c, s["strategy"], known, cands)
                e = expert.get((s["id"], pname, c["id"]))
                rows.append({"state": s["id"], "task": s["task"], "strategy": s["strategy"], "step": len(s["lines"]),
                             "profile": pname, "candidate": c["id"], "method": c["method"],
                             "cand_strategy": c["strategy"], "closes": int(c["closes"]), "hint": c["hint"],
                             "author": a, "expert": "" if e is None else e})
                if (e if use_expert else a) == 1:
                    good.add(c["id"])
            if not good:
                continue
            ids = [c["id"] for c in cands]
            scores["random"].append(random_metrics(len(ids), len(good)))
            scores["kb_order"].append(rr_metrics([c["id"] for c in sorted(cands, key=lambda c: c["order"])], good))
            scores["no_profile"].append(rr_metrics([c["id"] for c in rank(s["rec"], ALL)], good))
            for policy in policies:
                scores[policy].append(rr_metrics([c["id"] for c in ranked_for(s, policy, known)], good))
    results["E_author_labels"] = {k: {"precision_at_1": mean([v[0] for v in vals]), "hit_at_3": mean([v[1] for v in vals]),
                                      "mrr": mean([v[2] for v in vals])} for k, vals in scores.items()}
    results["E_cases"] = len(scores["random"])
    single = sum(1 for s in st if s["task"] not in HOLDOUT for _ in PROFILES if len(s["rec"]["candidates"]) == 1)
    results["E_single_candidate_cases"] = single
    with labels_path.open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader(); w.writerows(rows)

    # Бланк для сліпої розмітки: без балів, без порядку ранжування, кандидати перемішано.
    rng2 = random.Random(7)
    for s in st:
        if s["task"] in HOLDOUT:
            continue
        cands = list(s["rec"]["candidates"])
        rng2.shuffle(cands)
        for pname, known in PROFILES.items():
            for c in cands:
                blind.append({"state": s["id"], "goal": s["rec"]["goal"], "profile": pname,
                              "mastered_methods": ", ".join(known) or "—", "candidate": c["id"],
                              "hint": c["hint"], "lean": c["tacticNote"], "rater1": "", "rater2": ""})
    with (out_dir / "blind_sheet.csv").open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(blind[0].keys()))
        w.writeheader(); w.writerows(blind)

    (out_dir / "results.json").write_text(json.dumps(results, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(results, ensure_ascii=False, indent=2))


def kappa(path):
    """Каппа Коена між двома оцінювачами бланку blind_sheet.csv (колонки rater1, rater2)."""
    pairs = []
    with open(path, encoding="utf-8") as f:
        for r in csv.DictReader(f):
            if r["rater1"] in ("0", "1") and r["rater2"] in ("0", "1"):
                pairs.append((int(r["rater1"]), int(r["rater2"])))
    n = len(pairs)
    po = sum(a == b for a, b in pairs) / n
    p1 = sum(a for a, _ in pairs) / n
    p2 = sum(b for _, b in pairs) / n
    pe = p1 * p2 + (1 - p1) * (1 - p2)
    return (po - pe) / (1 - pe) if pe < 1 else 1.0


if __name__ == "__main__":
    if "--kappa" in sys.argv:
        print("Каппа Коена:", round(kappa(ROOT / "experiment" / "blind_sheet.csv"), 3))
    else:
        main()
