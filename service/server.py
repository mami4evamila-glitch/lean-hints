"""HTTP-мікросервіс рекомендацій підказок для доведень у Lean 4.

Лише стандартна бібліотека Python. Запуск:  python3 server.py  →  http://localhost:8765

* перевіряє доведення студента (Lean 4) і пояснює помилки українською;
* будує підказку: Lean ранжує кроки командою `recommend`, сервіс враховує профіль студента;
* знаходить рядок, після якого доведення зайшло в глухий кут;
* не дає виконати сторонній код (#eval, run_tac тощо) — дозволені лише тактики доведення;
* зберігає профіль (стани методів) і журнал дій у SQLite.
"""
import json
import os
import re
import shutil
import sqlite3
import subprocess
import tempfile
import time
import traceback
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = Path(os.environ.get("LEAN_DIR", ROOT / "lean"))
WEB_DIR = ROOT / "web"
DB_PATH = Path(os.environ.get("DB_PATH", ROOT / "data" / "hints.db"))
PORT = int(os.environ.get("PORT", "8765"))
HOST = os.environ.get("HOST", "127.0.0.1")
LEAN_TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "30"))
METHODS = json.loads((Path(__file__).parent / "methods.json").read_text(encoding="utf-8"))

# ---------- банк задач ----------

TASKS = {
    "odd_add_odd": ("Сума двох непарних чисел парна",
                    "Нехай a і b — цілі числа, a непарне (умова ha) і b непарне (умова hb). Доведіть, що a + b парне.",
                    "(a b : Int) (ha : Odd a) (hb : Odd b) : Even (a + b)"),
    "even_add_even": ("Сума двох парних чисел парна",
                      "Нехай a і b — парні цілі числа (умови ha і hb). Доведіть, що a + b парне.",
                      "(a b : Int) (ha : Even a) (hb : Even b) : Even (a + b)"),
    "odd_add_even": ("Сума непарного і парного числа непарна",
                     "Нехай a непарне (умова ha), b парне (умова hb). Доведіть, що a + b непарне.",
                     "(a b : Int) (ha : Odd a) (hb : Even b) : Odd (a + b)"),
    "odd_sub_odd": ("Різниця двох непарних чисел парна",
                    "Нехай a і b — непарні цілі числа (умови ha і hb). Доведіть, що a − b парне.",
                    "(a b : Int) (ha : Odd a) (hb : Odd b) : Even (a - b)"),
    "three_odd_add_one": ("Число 3a + 1 парне для непарного a",
                          "Нехай a — непарне ціле число (умова ha). Доведіть, що 3a + 1 парне.",
                          "(a : Int) (ha : Odd a) : Even (3 * a + 1)"),
}
DEFAULT_TASK = "odd_add_odd"


def header(task_id):
    return f"import LeanHints\nopen Hints\n\ntheorem {task_id} {TASKS[task_id][2]} := by\n"


HEADER_LINES = 4

DEMO_STUDENTS = {
    "s1": ("Новачок", {}),
    "s2": ("Знає означення", {"definition": "mastered"}),
    "s3": ("Знає остачі", {"definition": "mastered", "modular": "mastered"}),
    "s4": ("Досвідчений", {"definition": "mastered", "modular": "mastered", "automation": "mastered"}),
}

# ---------- перевірка вводу ----------

MAX_LINES, MAX_CHARS, MAX_LINE = 40, 3000, 300
ALLOWED_TACTICS = {
    "obtain", "rcases", "cases", "rintro", "intro", "intros", "refine", "exact", "apply", "have", "show",
    "unfold", "omega", "simp", "simp_all", "rw", "rewrite", "rfl", "constructor", "assumption", "skip",
    "exists", "trivial", "contradiction", "exfalso", "by_cases", "induction", "generalize", "specialize",
    "subst", "change", "let", "suffices", "first", "try", "repeat", "all_goals", "any_goals", "focus",
    "case", "next", "calc", "decide", "norm_cast", "push_cast", "left", "right", "use",
}
FORBIDDEN = [
    (r"#", "Команди Lean (#eval, #check тощо) у доведенні заборонені — пиши лише кроки доведення."),
    (r"\brun_\w+|\belab\b|\bmacro\b|\bsyntax\b|\bimport\b|\bnative_decide\b|\bunsafe\b|\bIO\b|"
     r"\bdbg_trace\b|\battribute\b|\binitialize\b|\bset_option\b|\bLean\.|\bbuiltin",
     "Ця конструкція виконує код або змінює налаштування Lean, тому в доведенні заборонена."),
    (r"\b(sorry|admit)\b", "sorry та admit не доводять твердження, а лише пропускають крок, тому тут заборонені."),
    (r"\brecommend\b", "Підказку отримуй кнопкою «Підказка», а не командою в доведенні."),
    (r"\b(exact|apply|rw|simp|simp_all|aesop|hint)\?",
     "Автоматичний пошук розв'язку (exact? тощо) тут вимкнено: мета — дійти до доведення самостійно."),
    (r"^\s*(theorem|lemma|def|example|instance|axiom|namespace|section|open|end|variable)\b",
     "Пиши лише кроки доведення, без нових теорем, означень і команд."),
]


def prepare_lines(body):
    """Прибирає порожні рядки й спільний відступ, зберігаючи вкладеність."""
    lines = [l.replace("\t", "  ").rstrip() for l in body.splitlines()]
    lines = [l for l in lines if l.strip()]
    if not lines:
        return []
    indent = min(len(l) - len(l.lstrip()) for l in lines)
    return [l[indent:] for l in lines]


def validate(body):
    """Повертає список проблем [{line, message}]; порожній список — можна запускати Lean."""
    if not isinstance(body, str):
        return [{"line": 0, "message": "Доведення має бути текстом."}]
    if len(body) > MAX_CHARS:
        return [{"line": 0, "message": f"Доведення задовге (більше {MAX_CHARS} символів)."}]
    lines = prepare_lines(body)
    if len(lines) > MAX_LINES:
        return [{"line": 0, "message": f"Забагато рядків (більше {MAX_LINES})."}]
    problems = []
    for i, line in enumerate(lines, 1):
        if len(line) > MAX_LINE:
            problems.append({"line": i, "message": "Рядок задовгий."})
            continue
        for pattern, reason in FORBIDDEN:
            if re.search(pattern, line):
                problems.append({"line": i, "message": reason})
                break
        else:
            if line.startswith(" ") and not line.lstrip().startswith("·"):
                continue  # продовження попереднього рядка або вкладений блок
            for part in re.split(r"<;>|;", line):
                word = re.match(r"[\s·.(]*([A-Za-z_][\w']*)", part)
                if part.strip() and (not word or word.group(1) not in ALLOWED_TACTICS):
                    name = word.group(1) if word else part.strip()[:20]
                    problems.append({"line": i, "message": f"Lean не знає тактики «{name}» або вона тут недоступна. "
                                                           f"Перевір написання (наприклад: obtain, refine, have, omega)."})
                    break
    return problems


# ---------- пояснення помилок Lean ----------

EXPLAIN = [
    (r"unknown tactic", "Lean не знає такої тактики. Перевір написання."),
    (r"Unknown identifier `([^`]+)`",
     "Невідоме ім'я `{0}`: такої змінної чи умови ще немає. Подивись, що є в стані доведення над ⊢."),
    (r"unexpected token '<'", "Для пар використовуй кутові дужки ⟨ ⟩ (кнопки «Вставити»), а не знаки < >."),
    (r"unexpected token ','; expected '\)'", "Схоже, використано круглі дужки ( ) замість кутових ⟨ ⟩."),
    (r"requires either an expected type or a value",
     "Після шаблону ⟨…⟩ треба написати := і умову, з якої береться значення, наприклад: obtain ⟨k, hk⟩ := ha."),
    (r"[Tt]ype mismatch", "Тип не збігається: цей вираз доводить інше твердження, ніж потрібна ціль."),
    (r"omega could not prove the goal",
     "omega не змогла довести ціль. Або ціль хибна (наприклад, обрано невдале r), або спершу треба розкрити означення."),
    (r"No goals to be solved", "Доведення вже завершене — цей рядок зайвий."),
    (r"failed to unfold", "Тут уже нічого розкривати — означення розкрито раніше."),
    (r"is not an inductive datatype", "З цього виразу не можна дістати значення через obtain — застосуй obtain до умови (ha, hb…)."),
    (r"expected token|unexpected token|unexpected identifier",
     "Lean не зміг прочитати рядок. Перевір символи: можливо, трапилась кирилична літера або зайвий знак."),
]


def explain(message):
    for pattern, text in EXPLAIN:
        m = re.search(pattern, message)
        if m:
            return text.format(*m.groups())
    return None


# ---------- база даних ----------

def db():
    DB_PATH.parent.mkdir(parents=True, exist_ok=True)
    con = sqlite3.connect(DB_PATH, timeout=10)
    con.row_factory = sqlite3.Row
    return con


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def init_db():
    with db() as con:
        con.executescript("""
        CREATE TABLE IF NOT EXISTS student (id TEXT PRIMARY KEY, name TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS method_state (
            student_id TEXT NOT NULL, method TEXT NOT NULL,
            state TEXT NOT NULL CHECK (state IN ('mastered','not_mastered','unknown')),
            updated_at TEXT NOT NULL, PRIMARY KEY (student_id, method));
        CREATE TABLE IF NOT EXISTS journal (
            id INTEGER PRIMARY KEY AUTOINCREMENT, student_id TEXT NOT NULL, task_id TEXT,
            ts TEXT NOT NULL, event TEXT NOT NULL, details TEXT);
        """)
        cols = [r[1] for r in con.execute("PRAGMA table_info(journal)")]
        if "task_id" not in cols:
            con.execute("ALTER TABLE journal ADD COLUMN task_id TEXT")
        for sid in DEMO_STUDENTS:
            if not con.execute("SELECT 1 FROM student WHERE id = ?", (sid,)).fetchone():
                reset_student(con, sid)


def reset_student(con, sid, mode="initial"):
    """Скидання профілю.
    mode="initial" — повернути початковий профіль демо-студента (так його задав викладач:
                     у «Досвідченого» методи лишаються опанованими — це не помилка, а його вихідний стан);
    mode="empty"   — очистити повністю: усі методи «невідомо», як у нового студента.
    В обох випадках журнал дій студента очищається, тож профіль не «відновиться» з журналу."""
    name, states = DEMO_STUDENTS[sid]
    if mode == "empty":
        states = {}
    con.execute("INSERT OR REPLACE INTO student VALUES (?, ?)", (sid, name))
    con.execute("DELETE FROM method_state WHERE student_id = ?", (sid,))
    for m in METHODS:
        con.execute("INSERT INTO method_state VALUES (?, ?, ?, ?)",
                    (sid, m, states.get(m, "unknown"), now()))
    con.execute("DELETE FROM journal WHERE student_id = ?", (sid,))
    con.commit()


def profile(con, sid):
    rows = con.execute("SELECT method, state FROM method_state WHERE student_id = ?", (sid,)).fetchall()
    return {r["method"]: r["state"] for r in rows}


def set_state(con, sid, method, state):
    con.execute("INSERT OR REPLACE INTO method_state VALUES (?, ?, ?, ?)", (sid, method, state, now()))


def log(con, sid, task_id, event, details):
    con.execute("INSERT INTO journal (student_id, task_id, ts, event, details) VALUES (?, ?, ?, ?, ?)",
                (sid, task_id, now(), event, json.dumps(details, ensure_ascii=False)))


# ---------- запуск Lean ----------

def lake_cmd():
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    return [lake, "env", "lean", "--json"]


def source(task_id, lines, extra=None):
    body = list(lines) + ([extra] if extra else [])
    if not body:
        body = ["skip"]
    return header(task_id) + "".join("  " + l + "\n" for l in body)


def run_lean(src):
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(src)
        path = f.name
    try:
        proc = subprocess.run(lake_cmd() + [path], cwd=LEAN_DIR, capture_output=True, text=True,
                              timeout=LEAN_TIMEOUT)
    finally:
        os.unlink(path)
    msgs = []
    for line in proc.stdout.splitlines():
        try:
            msgs.append(json.loads(line))
        except json.JSONDecodeError:
            pass
    return msgs


def analyse(msgs, n_lines):
    errors, goals = [], None
    for m in msgs:
        data = m.get("data", "")
        if m.get("severity") != "error" or data.startswith("RECOMMEND_JSON"):
            continue
        if data.startswith("unsolved goals"):
            goals = data.split("\n", 1)[1] if "\n" in data else ""
            continue
        line = min(max(1, m.get("pos", {}).get("line", 1) - HEADER_LINES), max(n_lines, 1))
        errors.append({"line": line, "message": data, "explanation": explain(data)})
    notes = []
    if goals and goals.count("case ") >= 2:
        notes.append("Ціль розбилась на кілька випадків. Якщо ти хотів(ла) дістати значення з умови, "
                     "застосуй obtain до умови (ha, hb…), а не до самого числа.")
    return {"errors": errors, "goals": goals, "notes": notes, "solved": not errors and goals is None}


def check(task_id, lines):
    return analyse(run_lean(source(task_id, lines)), len(lines))


def lean_recommend(task_id, lines, known):
    msgs = run_lean(source(task_id, lines, f'recommend "{",".join(known)}"'))
    rec = None
    for m in msgs:
        data = m.get("data", "")
        if data.startswith("RECOMMEND_JSON:"):
            rec = json.loads(data[len("RECOMMEND_JSON:"):])
    return rec, analyse(msgs, len(lines))


# ---------- логіка рекомендації ----------

def decide(con, sid, task_id, rec, prof):
    """Перетворює ранжовані кандидати на відповідь з урахуванням профілю студента."""
    if rec.get("done"):
        return {"type": "done", "message": "Усі цілі вже доведено. Натисни «Перевірити»."}
    cands = rec.get("candidates", [])
    if not cands:
        return {"type": "none", "message": "У базі знань немає допустимого кроку для цього стану."}
    best = cands[0]
    method = best["method"]
    mstate = prof.get(method, "unknown")
    base = {"strategy": rec["strategy"], "goal": rec["goal"], "candidates": cands, "method": method,
            "methodTitle": METHODS[method]["title"], "methodState": mstate}
    log(con, sid, task_id, "recommend", {"best": best["id"], "method": method, "methodState": mstate,
                                         "strategy": rec["strategy"]})
    if mstate == "mastered":
        return {**base, "type": "hint", "hint": best["hint"], "tacticNote": best["tacticNote"], "moveId": best["id"]}
    if mstate == "unknown":
        return {**base, "type": "question", "question": METHODS[method]["question"]}
    return {**base, "type": "material", "material": METHODS[method]["material"]}


def recommend(con, sid, task_id, body):
    problems = validate(body)
    if problems:
        return {"type": "invalid", "errors": problems}
    lines = prepare_lines(body)
    prof = profile(con, sid)
    known = [m for m, s in prof.items() if s == "mastered"]
    rec, state = lean_recommend(task_id, lines, known)
    if rec is None:
        # Є помилка: будуємо підказку від стану перед першим хибним рядком.
        bad = min((e["line"] for e in state["errors"]), default=len(lines))
        prev, _ = lean_recommend(task_id, lines[:bad - 1], known)
        res = {"type": "error", "errors": state["errors"], "line": bad,
               "message": f"Рядок {bad} містить помилку. Ось підказка для стану перед ним."}
        if prev and not prev.get("deadEnd"):
            res["next"] = decide(con, sid, task_id, prev, prof)
        return res
    if rec.get("deadEnd"):
        # Шукаємо найдовший початок доведення, з якого ще можна дійти до мети.
        cut = len(lines) - 1
        good = None
        while cut >= 0:
            prev, _ = lean_recommend(task_id, lines[:cut], known)
            if prev and not prev.get("deadEnd"):
                good = prev
                break
            cut -= 1
        bad = cut + 1
        log(con, sid, task_id, "dead_end", {"line": bad, "text": lines[bad - 1] if bad >= 1 else ""})
        res = {"type": "deadend", "line": bad, "lineText": lines[bad - 1] if bad >= 1 else "",
               "goal": rec["goal"],
               "message": f"Ціль у такому вигляді довести неможливо. Доведення зайшло в глухий кут на рядку {bad}: "
                          f"цей крок треба змінити."}
        if good:
            res["next"] = decide(con, sid, task_id, good, prof)
        return res
    return decide(con, sid, task_id, rec, prof)


MASTERY_EVIDENCE = 2  # скільки успішних доведень з методом робить його «опанованим»


def methods_used(lines):
    """Які методи студент застосував у доведенні (за текстом кроків)."""
    text = "\n".join(lines)
    used = set()
    if re.search(r"\b(obtain|rcases|unfold)\b|refine\s*⟨", text) and "% 2" not in text:
        used.add("definition")
    if "% 2" in text:
        used.add("modular")
    if re.search(r"\bomega\b", text):
        used.add("automation")
    return sorted(used)


def update_profile_from_journal(con, sid, task_id, lines):
    """Уточнення профілю за журналом: метод зі станом «невідомо», застосований щонайменше
    в MASTERY_EVIDENCE успішних доведеннях різних задач, стає «опанованим»."""
    used = methods_used(lines)
    log(con, sid, task_id, "solved", {"methods": used})
    prof = profile(con, sid)
    promoted = []
    for m in used:
        if prof.get(m) != "unknown":
            continue
        rows = con.execute("SELECT DISTINCT task_id FROM journal WHERE student_id = ? AND event = 'solved' "
                           "AND details LIKE ?", (sid, f'%"{m}"%')).fetchall()
        if len(rows) >= MASTERY_EVIDENCE:
            set_state(con, sid, m, "mastered")
            log(con, sid, task_id, "profile_update", {"method": m, "state": "mastered", "evidence": len(rows)})
            promoted.append(m)
    return promoted


def normalise(ans):
    s = ans.lower().strip()
    s = re.split(r",|;|\bде\b|\bwhere\b", s)[0]
    s = re.sub(r"\s+", "", s).replace("·", "*").replace("×", "*").replace("−", "-")
    return s.rstrip(".!")


def answer(con, sid, task_id, method, text):
    ok = re.match(METHODS[method]["answerPattern"], normalise(text)) is not None
    set_state(con, sid, method, "mastered" if ok else "not_mastered")
    log(con, sid, task_id, "answer", {"method": method, "answer": text, "correct": ok})
    if ok:
        return {"correct": True, "message": "Правильно! Тепер підказка до наступного кроку."}
    return {"correct": False, "expected": METHODS[method]["answerExample"],
            "message": "Поки що не так. Ось короткий матеріал за цим методом.",
            "material": METHODS[method]["material"]}


# ---------- HTTP ----------

class BadRequest(Exception):
    pass


class Handler(BaseHTTPRequestHandler):
    def _send(self, code, payload, ctype="application/json; charset=utf-8"):
        body = payload if isinstance(payload, bytes) else json.dumps(payload, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Cache-Control", "no-store")  # профіль змінюється — браузер не повинен показувати старий
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_OPTIONS(self):
        self._send(204, b"")

    def do_GET(self):
        path = self.path.split("?")[0]
        try:
            if path in ("/", "/index.html"):
                return self._send(200, (WEB_DIR / "index.html").read_bytes(), "text/html; charset=utf-8")
            with db() as con:
                if path == "/api/tasks":
                    return self._send(200, [{"id": k, "title": v[0], "statement": v[1], "header": header(k).strip()}
                                            for k, v in TASKS.items()])
                if path == "/api/students":
                    rows = con.execute("SELECT id, name FROM student ORDER BY id").fetchall()
                    return self._send(200, [{"id": r["id"], "name": r["name"], "profile": profile(con, r["id"])}
                                            for r in rows])
                if path == "/api/methods":
                    return self._send(200, {m: {"title": v["title"]} for m, v in METHODS.items()})
                if path.startswith("/api/journal/"):
                    sid = path.rsplit("/", 1)[1]
                    rows = con.execute("SELECT ts, task_id, event, details FROM journal WHERE student_id = ? "
                                       "ORDER BY id DESC LIMIT 30", (sid,)).fetchall()
                    return self._send(200, [{"ts": r["ts"], "taskId": r["task_id"], "event": r["event"],
                                             "details": json.loads(r["details"] or "{}")} for r in rows])
            self._send(404, {"error": "not found"})
        except Exception:
            traceback.print_exc()
            self._send(500, {"error": "Внутрішня помилка сервісу"})

    def do_POST(self):
        try:
            length = int(self.headers.get("Content-Length", 0) or 0)
            if length > 100_000:
                raise BadRequest("Запит завеликий")
            try:
                req = json.loads(self.rfile.read(length) or b"{}")
            except (json.JSONDecodeError, UnicodeDecodeError):
                raise BadRequest("Некоректний JSON")
            if not isinstance(req, dict):
                raise BadRequest("Очікується JSON-об'єкт")
            sid = req.get("studentId", "s1")
            task_id = req.get("taskId", DEFAULT_TASK)
            if sid not in DEMO_STUDENTS:
                raise BadRequest("Невідомий студент")
            if task_id not in TASKS:
                raise BadRequest("Невідома задача")
            with db() as con:
                if self.path == "/api/check":
                    body = req.get("body", "")
                    problems = validate(body)
                    if problems:
                        return self._send(200, {"errors": problems, "goals": None, "notes": [], "solved": False,
                                                "invalid": True})
                    lines = prepare_lines(body)
                    res = check(task_id, lines)
                    log(con, sid, task_id, "check", {"solved": res["solved"], "errors": len(res["errors"])})
                    if res["solved"]:
                        res["profileUpdated"] = update_profile_from_journal(con, sid, task_id, lines)
                    return self._send(200, res)
                if self.path == "/api/recommend":
                    return self._send(200, recommend(con, sid, task_id, req.get("body", "")))
                if self.path == "/api/answer":
                    method = req.get("method")
                    if method not in METHODS:
                        raise BadRequest("Невідомий метод")
                    text = req.get("answer", "")
                    if not isinstance(text, str) or len(text) > 200:
                        raise BadRequest("Відповідь має бути коротким текстом")
                    return self._send(200, answer(con, sid, task_id, method, text))
                if self.path == "/api/material-read":
                    method = req.get("method")
                    if method not in METHODS:
                        raise BadRequest("Невідомий метод")
                    set_state(con, sid, method, "unknown")
                    log(con, sid, task_id, "material_read", {"method": method})
                    return self._send(200, {"ok": True})
                if self.path == "/api/reset":
                    mode = req.get("mode", "initial")
                    if mode not in ("initial", "empty"):
                        raise BadRequest("Невідомий режим скидання")
                    reset_student(con, sid, mode)
                    return self._send(200, {"ok": True, "mode": mode, "profile": profile(con, sid)})
            self._send(404, {"error": "not found"})
        except BadRequest as e:
            self._send(400, {"error": str(e)})
        except subprocess.TimeoutExpired:
            self._send(504, {"error": "Lean не відповів вчасно"})
        except Exception:
            traceback.print_exc()
            self._send(500, {"error": "Внутрішня помилка сервісу"})

    def log_message(self, fmt, *args):
        pass


if __name__ == "__main__":
    init_db()
    print(f"Сервіс підказок: http://localhost:{PORT}  (Lean-проєкт: {LEAN_DIR})")
    ThreadingHTTPServer((HOST, PORT), Handler).serve_forever()
