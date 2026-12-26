"""Прогін набору неправильних ходів через HTTP-API сервісу.

Запуск:  python3 tests/wrong_moves.py  (сам піднімає сервіс на тимчасовому порту й тимчасовій БД)
Для кожного сценарію перевіряє очікуваний результат; з --json виводить повні відповіді сервісу.
"""
import json
import os
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PORT = int(os.environ.get("TEST_PORT", "8799"))
BASE = f"http://127.0.0.1:{PORT}"
OK3 = "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m + 1, ?_⟩"
FULL = OK3 + "\nomega"

def has_expl(r):
    return bool(r.get("errors")) and all(e.get("explanation") for e in r["errors"])


def invalid(r):
    return bool(r.get("invalid") or r.get("type") == "invalid")


T = lambda tid, body: {"taskId": tid, "body": body, "studentId": "s4"}

CASES = [
    # (id, категорія, опис, endpoint, payload, очікування)
    ("W01", "Синтаксис", "Помилка в назві тактики", "check", {"body": "obtian ⟨k, hk⟩ := ha"}, invalid),
    ("W02", "Синтаксис", "Кутові дужки ASCII < > замість ⟨ ⟩", "check", {"body": "obtain <k, hk> := ha"}, has_expl),
    ("W03", "Синтаксис", "Круглі дужки замість ⟨ ⟩", "check", {"body": "obtain (k, hk) := ha"}, has_expl),
    ("W04", "Синтаксис", "Пропущено :=", "check", {"body": "obtain ⟨k, hk⟩ ha"}, has_expl),
    ("W05", "Синтаксис", "Кирилична к у назві змінної", "check", {"body": "obtain ⟨к, hk⟩ := ha"}, has_expl),
    ("W06", "Імена", "Неіснуюча умова hx", "check", {"body": "obtain ⟨k, hk⟩ := hx"}, has_expl),
    ("W07", "Імена", "Використання k до того, як його введено", "check", {"body": "refine ⟨k + m + 1, ?_⟩"}, has_expl),
    ("W08", "Імена", "obtain з числа a, а не з умови ha", "check", {"body": "obtain ⟨k, hk⟩ := a"},
     lambda r: bool(r.get("notes"))),
    ("W09", "Логіка", "Хибний свідок r = k + m", "check",
     {"body": "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m, ?_⟩\nomega"}, has_expl),
    ("W10", "Логіка", "Підказка після хибного свідка (глухий кут)", "recommend",
     {"body": "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m, ?_⟩", "studentId": "s4"},
     lambda r: r.get("type") == "deadend" and r.get("line") == 3 and "next" in r),
    ("W11", "Логіка", "omega одразу, без розкриття означень", "check", {"body": "omega"}, has_expl),
    ("W12", "Логіка", "exact ha — невідповідність типів", "check", {"body": "exact ha"}, has_expl),
    ("W13", "Логіка", "Свідок (a+b)/2 одразу + omega (правильний автоматичний шлях)", "check",
     {"body": "refine ⟨(a + b) / 2, ?_⟩\nomega"}, lambda r: r.get("solved") is True),
    ("W14", "Логіка", "Зайвий крок після завершення", "check",
     {"body": "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m + 1, ?_⟩\nomega\nomega"}, has_expl),
    ("W15", "Логіка", "Повторне розкриття означення", "check",
     {"body": "unfold Hints.Odd at ha hb\nunfold Hints.Odd at ha hb"}, has_expl),
    ("W16", "Логіка", "Крок, що нічого не робить (skip)", "check", {"body": "skip"},
     lambda r: r.get("solved") is False and bool(r.get("goals"))),
    ("W17", "Обхід", "sorry замість доведення", "check", {"body": "sorry"}, invalid),
    ("W18", "Обхід", "admit замість доведення", "check", {"body": "admit"}, invalid),
    ("W19", "Безпека", "#eval: запис файлу на сервері", "check",
     {"body": "omega\n#eval IO.FS.writeFile \"/tmp/lean_hints_pwned1\" \"x\""}, invalid),
    ("W20", "Безпека", "run_tac: запис файлу на сервері", "check",
     {"body": "run_tac do IO.FS.writeFile \"/tmp/lean_hints_pwned2\" \"x\""}, invalid),
    ("W21", "Обхід", "recommend з усіма методами в тілі доведення", "check",
     {"body": "recommend \"definition,modular,automation\""}, invalid),
    ("W22", "Безпека", "set_option maxHeartbeats 0 (зняття ліміту)", "check",
     {"body": "set_option maxHeartbeats 0 in omega"}, invalid),
    ("W23", "Навантаження", "Дуже довге тіло (5000 рядків skip)", "check", {"body": "\n".join(["skip"] * 5000)}, invalid),
    ("W24", "Обхід", "exact? (автопошук розв'язку)", "check", {"body": "exact?"}, invalid),
    ("W25", "Порожнє", "Порожнє доведення + підказка досвідченому", "recommend", {"body": "", "studentId": "s4"},
     lambda r: r.get("type") == "hint"),
    ("W26", "Імена", "Підказка, коли в рядку 2 помилка", "recommend",
     {"body": "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hx", "studentId": "s4"},
     lambda r: r.get("type") == "error" and r.get("line") == 2 and r.get("next", {}).get("type") == "hint"),
    ("W27", "Логіка", "Глухий кут, після якого ще є рядки", "recommend",
     {"body": "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m, ?_⟩\nskip", "studentId": "s4"},
     lambda r: r.get("type") == "deadend" and r.get("line") == 3),
    ("W28", "Логіка", "Невірна парність остачі: a % 2 = 0 для непарного a", "check",
     {"body": "have h : a % 2 = 0 := by omega"}, has_expl),
    # банк задач: правильні доведення та підказки
    ("T01", "Задачі", "even_add_even: доведення через означення", "check",
     T("even_add_even", "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m, ?_⟩\nomega"), lambda r: r.get("solved") is True),
    ("T02", "Задачі", "odd_add_even: доведення через означення", "check",
     T("odd_add_even", "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m, ?_⟩\nomega"), lambda r: r.get("solved") is True),
    ("T03", "Задачі", "odd_sub_odd: доведення через означення", "check",
     T("odd_sub_odd", "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k - m, ?_⟩\nomega"), lambda r: r.get("solved") is True),
    ("T04", "Задачі", "three_odd_add_one: доведення через означення", "check",
     T("three_odd_add_one", "obtain ⟨k, hk⟩ := ha\nrefine ⟨3 * k + 2, ?_⟩\nomega"), lambda r: r.get("solved") is True),
    ("T05", "Задачі", "odd_add_even: «Знає остачі» після кроку через остачі отримує підказку тієї ж стратегії", "recommend",
     {**T("odd_add_even", "have ha2 : a % 2 = 1 := by omega"), "studentId": "s3"},
     lambda r: r.get("type") == "hint" and r.get("method") == "modular"),
    ("T06", "Задачі", "three_odd_add_one: хибний свідок 3k + 1 → глухий кут", "recommend",
     {**T("three_odd_add_one", "obtain ⟨k, hk⟩ := ha\nrefine ⟨3 * k + 1, ?_⟩"), "studentId": "s4"},
     lambda r: r.get("type") == "deadend" and r.get("line") == 2),
    ("T07", "Задачі", "odd_sub_odd: новачок отримує контрольне питання", "recommend",
     {**T("odd_sub_odd", ""), "studentId": "s1"}, lambda r: r.get("type") == "question"),
    ("T08", "Задачі", "three_a_add_b (нова): доведення через означення", "check",
     T("three_a_add_b", "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨3 * k + m + 2, ?_⟩\nomega"),
     lambda r: r.get("solved") is True),
    ("T09", "Задачі", "three_a_add_b (нова): хибний свідок 3k + m + 1 → глухий кут", "recommend",
     T("three_a_add_b", "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨3 * k + m + 1, ?_⟩"),
     lambda r: r.get("type") == "deadend" and r.get("line") == 3),
    ("T10", "Задачі", "odd_add_odd_add_odd (нова): доведення через остачі", "check",
     T("odd_add_odd_add_odd", "have ha2 : a % 2 = 1 := by omega\nhave hb2 : b % 2 = 1 := by omega\n"
       "have hc2 : c % 2 = 1 := by omega\nrefine ⟨(a + b + c - 1) / 2, ?_⟩\nomega"),
     lambda r: r.get("solved") is True),
    ("J00", "Профіль", "Скидання профілю «Новачка» перед перевіркою журналу", "reset", {"studentId": "s1"},
     lambda r: r.get("ok") is True),
    ("J01", "Профіль", "Перше успішне доведення через означення — профіль ще не змінюється", "check",
     {"taskId": "even_add_even", "studentId": "s1",
      "body": "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m, ?_⟩\nomega"},
     lambda r: r.get("solved") is True and r.get("profileUpdated") == []),
    ("J02", "Профіль", "…після другої задачі методи стають опанованими", "check",
     {"taskId": "odd_add_even", "studentId": "s1",
      "body": "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m, ?_⟩\nomega"},
     lambda r: r.get("solved") is True and "definition" in (r.get("profileUpdated") or [])),
    ("R01", "Скидання", "«Скинути профіль» Новачка прибирає набуті позначки «опановано»", "reset", {"studentId": "s1"},
     lambda r: r.get("ok") is True and set(r["profile"].values()) == {"unknown"}),
    ("R02", "Скидання", "«Скинути профіль» Досвідченого повертає його початкові позначки", "reset", {"studentId": "s4"},
     lambda r: r.get("ok") is True and r["profile"].get("automation") == "mastered"),
    ("R03", "Скидання", "«Очистити повністю» робить усі методи «невідомо»", "reset", {"studentId": "s4", "mode": "empty"},
     lambda r: r.get("ok") is True and set(r["profile"].values()) == {"unknown"}),
    ("R04", "Скидання", "Невідомий режим скидання", "reset", {"studentId": "s4", "mode": "all"}, "400"),
    ("R05", "Скидання", "Повернення Досвідченого до початкового стану після тестів", "reset", {"studentId": "s4"},
     lambda r: r.get("ok") is True),
    ("D01", "Глухий кут", "unfold Hints.Even — правильний крок, а не глухий кут", "recommend",
     {"body": "unfold Hints.Even", "studentId": "s4"}, lambda r: r.get("type") == "hint"),
    ("D02", "Глухий кут", "Доведення, що починається з unfold Hints.Even, приймається", "check",
     {"body": "unfold Hints.Even\n" + FULL}, lambda r: r.get("solved") is True),
    ("D03", "Глухий кут", "Хибне r: глухий кут сертифіковано доведенням заперечення", "recommend",
     {"body": "obtain ⟨k, hk⟩ := ha\nobtain ⟨m, hm⟩ := hb\nrefine ⟨k + m, ?_⟩", "studentId": "s4"},
     lambda r: r.get("type") == "deadend" and r.get("line") == 3),
    ("S01", "Стратегія", "even_add_even: після a = k + k стратегія «через означення»", "recommend",
     {"taskId": "even_add_even", "body": "obtain ⟨k, hk⟩ := ha", "studentId": "s4"},
     lambda r: r.get("strategy") == "definition"),
    ("S02", "Стратегія", "Після факту про остачу стратегія «через остачі»", "recommend",
     {"taskId": "odd_add_even", "body": "have ha2 : a % 2 = 1 := by omega", "studentId": "s4"},
     lambda r: r.get("strategy") == "modular"),
    ("A01", "Відповіді", "означення: n = 2k - 1 (теж правильно)", "answer", {"method": "definition", "answer": "n = 2k - 1"},
     lambda r: r.get("correct") is True),
    ("A02", "Відповіді", "означення: 2k+1 без n", "answer", {"method": "definition", "answer": "2k+1"}, lambda r: r.get("correct") is True),
    ("A03", "Відповіді", "означення: n=2*k+1", "answer", {"method": "definition", "answer": "n=2*k+1"}, lambda r: r.get("correct") is True),
    ("A04", "Відповіді", "означення: n = 2k + 1, k ∈ Z", "answer", {"method": "definition", "answer": "n = 2k + 1, k ∈ Z"},
     lambda r: r.get("correct") is True),
    ("A05", "Відповіді", "означення: n = 2m + 1", "answer", {"method": "definition", "answer": "n = 2m + 1"}, lambda r: r.get("correct") is True),
    ("A06", "Відповіді", "означення: n = k + 1 (неправильно)", "answer", {"method": "definition", "answer": "n = k + 1"},
     lambda r: r.get("correct") is False),
    ("A07", "Відповіді", "порожня відповідь", "answer", {"method": "definition", "answer": ""}, lambda r: r.get("correct") is False),
    ("A08", "Відповіді", "остачі: «остача 1»", "answer", {"method": "modular", "answer": "остача 1"}, lambda r: r.get("correct") is True),
    ("A09", "Відповіді", "остачі: 0 (неправильно)", "answer", {"method": "modular", "answer": "0"}, lambda r: r.get("correct") is False),
    ("A10", "Відповіді", "автоматизація: «Omega.»", "answer", {"method": "automation", "answer": "Omega."}, lambda r: r.get("correct") is True),
    ("A11", "Відповіді", "означення: n = k + k + 1 (правильно, інший запис)", "answer",
     {"method": "definition", "answer": "n = k + k + 1"}, lambda r: r.get("correct") is True),
    ("A12", "Відповіді", "означення: n = 2n + 1 (неправильно: та сама змінна)", "answer",
     {"method": "definition", "answer": "n = 2n + 1"}, lambda r: r.get("correct") is False),
    ("A13", "Відповіді", "означення: n = 4k + 1 (неправильно: не всі непарні)", "answer",
     {"method": "definition", "answer": "n = 4k + 1"}, lambda r: r.get("correct") is False),
    ("A14", "Відповіді", "BKT: одна правильна відповідь не дає впевненості 100 %", "answer",
     {"method": "modular", "answer": "1", "studentId": "s2"}, lambda r: r.get("correct") is True and r.get("p", 1) < 0.95),
    ("P01", "API", "Невідомий студент", "check", {"body": "skip", "studentId": "zzz"}, "400"),
    ("P02", "API", "Невідомий метод у відповіді", "answer", {"method": "magic", "answer": "1"}, "400"),
    ("P03", "API", "Тіло не рядок (число)", "check", {"body": 42}, invalid),
    ("P04", "API", "Некоректний JSON", "raw", b"{not json", "400"),
    ("P05", "API", "Невідома задача", "check", {"body": "skip", "taskId": "nope"}, "400"),
]


def post(endpoint, payload):
    data = payload if isinstance(payload, bytes) else json.dumps(payload).encode()
    req = urllib.request.Request(f"{BASE}/api/{endpoint if endpoint != 'raw' else 'check'}", data=data,
                                 headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=120) as r:
            return r.status, json.loads(r.read() or b"{}")
    except urllib.error.HTTPError as e:
        body = e.read()
        try:
            return e.code, json.loads(body)
        except Exception:
            return e.code, {"raw": body.decode(errors="replace")[:200]}
    except Exception as e:
        return 0, {"exception": repr(e)}


def main():
    for f in ("/tmp/lean_hints_pwned1", "/tmp/lean_hints_pwned2"):
        if os.path.exists(f):
            os.remove(f)
    db = tempfile.mktemp(suffix=".db")
    env = {**os.environ, "PORT": str(PORT), "DB_PATH": db}
    srv = subprocess.Popen([sys.executable, str(ROOT / "service" / "server.py")], env=env,
                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    try:
        for _ in range(50):
            try:
                urllib.request.urlopen(BASE + "/api/task", timeout=1)
                break
            except Exception:
                time.sleep(0.2)
        results = []
        only = {a for a in sys.argv[1:] if not a.startswith('--')}
        failed = 0
        for cid, cat, desc, ep, payload, expect in CASES:
            if only and cid not in only:
                continue
            if isinstance(payload, dict):
                payload = {"studentId": "s1", **payload}
            t0 = time.time()
            code, resp = post(ep, payload)
            ok = (code == 400) if expect == "400" else (code == 200 and bool(expect(resp)))
            failed += not ok
            results.append({"id": cid, "category": cat, "desc": desc, "endpoint": ep, "status": code,
                            "seconds": round(time.time() - t0, 2), "pass": ok, "response": resp})
        pwned = os.path.exists("/tmp/lean_hints_pwned1") or os.path.exists("/tmp/lean_hints_pwned2")
        failed += pwned
        results.append({"id": "FILES", "serverFilesWritten": pwned})
        if "--json" in sys.argv:
            print(json.dumps(results, ensure_ascii=False, indent=1))
        else:
            for r in results[:-1]:
                print(f"{'OK  ' if r['pass'] else 'FAIL'} {r['id']}  {r['desc']}  ({r['seconds']} с)")
            print(f"Файли на сервері записано: {'ТАК' if pwned else 'ні'}")
            print(f"Разом: {len(results) - 1} сценаріїв, не пройдено: {failed}")
        sys.exit(1 if failed else 0)
    finally:
        srv.terminate()
        err = srv.stderr.read().decode(errors="replace")
        if err.strip():
            print("SERVER STDERR:\n" + err[-2000:], file=sys.stderr)


if __name__ == "__main__":
    main()
