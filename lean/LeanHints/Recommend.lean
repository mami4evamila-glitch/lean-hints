import Lean
import LeanHints.Moves

/-!
# Команда `recommend`

Рекомендаційна система на основі знань, вбудована в Lean:

1. читає поточний стан доведення (контекст);
2. визначає стратегію студента за вже зробленими кроками;
3. перевіряє, чи ціль ще можна довести (три результати: досяжна, спростована — сертифікований глухий кут, не встановлено);
4. породжує кроки з бази знань (`generateMoves`), пробує кожен і відкидає ті, які Lean
   не приймає або які нічого не змінюють (фільтрація);
5. ранжує решту за трьома критеріями: відповідність стратегії, вивченість методу,
   просування доведення (лише для вивчених методів);
6. виводить результат як JSON-рядок `RECOMMEND_JSON:{...}` (для HTTP-сервісу)
   і як читабельну підказку (для VS Code).

Використання: `recommend` (усі методи вважаються вивченими) або
`recommend "definition,modular"` (список вивчених методів студента).
-/

open Lean Elab Tactic Meta

namespace Hints

/-- Ваги критеріїв ранжування. -/
def wStrategy : Nat := 3
def wKnown    : Nat := 2
def wProgress : Nat := 1

structure Candidate where
  move      : Move
  score     : Nat
  closes    : Bool
  goalAfter : String
  order     : Nat

def goalText (g : MVarId) : MetaM String := do
  return toString (← ppGoal g)

/-- Стратегія студента за структурою умов у контексті цілі (а не за текстом):
* є рівність `x % 2 = c` — стратегія «через остачі»;
* є рівність `x = e`, де `x` — змінна, а `e` містить іншу змінну (свідка), наприклад
  `a = 2 * k + 1` або `a = k + k`, або розкрита умова вигляду `∃ …` — стратегія «через означення»;
* інакше стратегію ще не обрано. -/
def detectStrategy (g : MVarId) : MetaM String := g.withContext do
  let mut modular := false
  let mut definition := false
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).cleanupAnnotations
    if t.isAppOfArity ``Eq 3 then
      let lhs := t.getArg! 1
      let rhs := t.getArg! 2
      if lhs.isAppOfArity ``HMod.hMod 6 && isNumLit 2 (lhs.getArg! 5) then
        modular := true
      else if lhs.isFVar && rhs.hasFVar &&
              (rhs.find? (fun x => x.isFVar && x != lhs)).isSome then
        definition := true
    else if t.isAppOfArity ``Exists 2 then
      definition := true
  return if modular then "modular" else if definition then "definition" else "none"

/-- Бали відповідності стратегії (0–10). -/
def strategyPoints (current moveStrategy : String) : Nat :=
  if moveStrategy == current then 10
  else if current == "none" || moveStrategy == "any" then 5
  else 0

def errorCount : CoreM Nat := do
  return (← getThe Core.State).messages.toList.filter (·.severity == .error) |>.length

elab "recommend" prof:(ppSpace str)? : tactic => do
  let known : List String := match prof with
    | some s => ((s.getString.replace " " "").splitOn ",").filter (· ≠ "")
    | none => allMethods
  let goals ← getGoals
  if goals.isEmpty then
    logInfo m!"RECOMMEND_JSON:{(Json.mkObj [("done", toJson true)]).compress}"
    return
  let mainGoal ← goalText goals.head!
  let before ← goals.mapM fun g => goalText g
  let strategy ← detectStrategy goals.head!
  let saved ← saveState
  let errsBefore ← errorCount
  let (moves, solver, refuter) ← generateMoves goals.head!
  -- Перевірка досяжності цілі. Три можливі результати:
  --   «solvable»  — розв'язувач закрив ціль (ціль досяжна);
  --   «refuted»   — Lean ДОВІВ заперечення цілі (сертифікований глухий кут);
  --   «unknown»   — автоматика не встановила ні того, ні іншого (omega не є повною процедурою).
  let runOn (goal : MVarId) (tac : String) : TacticM Bool := do
    match Parser.runParserCategory (← getEnv) `tactic ("(" ++ tac ++ ")") with
    | .error _ => pure false
    | .ok stx =>
      let ok ← try
          setGoals [goal]
          withoutRecover <| evalTactic stx
          pure ((← getGoals).isEmpty && (← errorCount) == errsBefore)
        catch _ => pure false
      saved.restore
      pure ok
  let solvable ← runOn goals.head! solver
  let status ← if solvable then pure "solvable" else do
    let gt ← goals.head!.withContext do instantiateMVars (← goals.head!.getType)
    let ng ← goals.head!.withContext do mkFreshExprMVar (mkNot gt)
    let refuted ← runOn ng.mvarId! refuter
    pure (if refuted then "refuted" else "unknown")
  if status == "refuted" then
    let out := Json.mkObj [("done", toJson false), ("deadEnd", toJson true), ("status", toJson status),
      ("strategy", toJson strategy), ("known", toJson known), ("goal", toJson mainGoal),
      ("goalsCount", toJson goals.length), ("candidates", Json.arr #[])]
    logInfo m!"RECOMMEND_JSON:{out.compress}"
    logInfo m!"Глухий кут: Lean довів, що цю ціль довести неможливо. Схоже, один із попередніх кроків був хибним."
    return
  let mut cands : Array Candidate := #[]
  let mut idx := 0
  for m in moves do
    idx := idx + 1
    match Parser.runParserCategory (← getEnv) `tactic ("(" ++ m.tactic ++ ")") with
    | .error _ => continue
    | .ok tstx =>
      let res ← try
          withoutRecover <| evalTactic tstx
          let after ← getGoals
          let afterTxt ← after.mapM fun g => goalText g
          let errsAfter ← errorCount
          if errsAfter > errsBefore then pure none
          else pure (some (after.length, afterTxt))
        catch _ => pure none
      saved.restore
      match res with
      | none => continue
      | some (nAfter, afterTxt) =>
        if afterTxt == before then continue  -- крок нічого не змінив
        let closes := nAfter < goals.length
        let isKnown := known.contains m.method
        let knownPts := if isKnown then 10 else 0
        -- Просування враховується лише для вивчених методів: крок, який «робить усе
        -- за студента» невідомим йому методом, не є навчальним кроком.
        let progress := if !isKnown then 0 else if closes then 10 else 5
        let score := wStrategy * strategyPoints strategy m.strategy
                   + wKnown * knownPts + wProgress * progress
        cands := cands.push { move := m, score, closes,
                              goalAfter := afterTxt.headD "", order := idx }
  -- Нічиї розв'язуються явним критерієм елементарності кроку, а потім порядком у базі знань.
  let sorted := cands.qsort (fun a b => a.score > b.score ||
    (a.score == b.score && (a.move.level < b.move.level ||
      (a.move.level == b.move.level && a.order < b.order))))
  let candJson := sorted.toList.map fun c => Json.mkObj [
    ("id", toJson c.move.id), ("method", toJson c.move.method),
    ("strategy", toJson c.move.strategy), ("tactic", toJson c.move.tactic),
    ("hint", toJson c.move.hint), ("tacticNote", toJson c.move.tacticNote),
    ("score", toJson c.score), ("closes", toJson c.closes), ("order", toJson c.order),
    ("level", toJson c.move.level),
    ("goalAfter", toJson c.goalAfter)]
  let out := Json.mkObj [
    ("done", toJson false), ("deadEnd", toJson false), ("status", toJson status),
    ("goalsCount", toJson goals.length),
    ("strategy", toJson strategy),
    ("known", toJson known), ("goal", toJson mainGoal),
    ("candidates", Json.arr candJson.toArray)]
  logInfo m!"RECOMMEND_JSON:{out.compress}"
  match sorted[0]? with
  | some best =>
    if status == "unknown" then
      logInfo m!"Увага: автоматично не вдалося встановити, чи можна довести цю ціль."
    logInfo m!"Підказка: {best.move.hint}\n(синтаксис Lean: {best.move.tacticNote})"
  | none => logInfo m!"Не знайдено допустимого кроку з бази знань."

end Hints
