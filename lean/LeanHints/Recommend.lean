import Lean
import LeanHints.Moves

/-!
# Команда `recommend`

Рекомендаційна система на основі знань, вбудована в Lean:

1. читає поточний стан доведення (контекст);
2. визначає стратегію студента за вже зробленими кроками;
3. перевіряє, чи ціль ще можна довести (інакше — «глухий кут»: попередній крок був хибним);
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

def containsStr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Стратегія студента за гіпотезами в поточній цілі. -/
def detectStrategy (txt : String) : String :=
  if containsStr txt "% 2" then "modular"
  else if containsStr txt "2 * " then "definition"
  else "none"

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
  let strategy := detectStrategy mainGoal
  let saved ← saveState
  let errsBefore ← errorCount
  let (moves, solver) ← generateMoves goals.head!
  -- Перевірка «глухого кута»: чи можна ще довести головну ціль?
  let solvable ← match Parser.runParserCategory (← getEnv) `tactic ("(" ++ solver ++ ")") with
    | .error _ => pure true
    | .ok sstx => do
      let ok ← try
          withoutRecover <| evalTactic sstx
          pure ((← errorCount) == errsBefore)
        catch _ => pure false
      saved.restore
      pure ok
  if !solvable then
    let out := Json.mkObj [("done", toJson false), ("deadEnd", toJson true),
      ("strategy", toJson strategy), ("known", toJson known), ("goal", toJson mainGoal),
      ("goalsCount", toJson goals.length), ("candidates", Json.arr #[])]
    logInfo m!"RECOMMEND_JSON:{out.compress}"
    logInfo m!"Глухий кут: цю ціль довести неможливо. Схоже, один із попередніх кроків був хибним."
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
  let sorted := cands.qsort (fun a b => a.score > b.score || (a.score == b.score && a.order < b.order))
  let candJson := sorted.toList.map fun c => Json.mkObj [
    ("id", toJson c.move.id), ("method", toJson c.move.method),
    ("strategy", toJson c.move.strategy), ("tactic", toJson c.move.tactic),
    ("hint", toJson c.move.hint), ("tacticNote", toJson c.move.tacticNote),
    ("score", toJson c.score), ("closes", toJson c.closes), ("order", toJson c.order),
    ("goalAfter", toJson c.goalAfter)]
  let out := Json.mkObj [
    ("done", toJson false), ("deadEnd", toJson false), ("goalsCount", toJson goals.length),
    ("strategy", toJson strategy),
    ("known", toJson known), ("goal", toJson mainGoal),
    ("candidates", Json.arr candJson.toArray)]
  logInfo m!"RECOMMEND_JSON:{out.compress}"
  match sorted[0]? with
  | some best => logInfo m!"Підказка: {best.move.hint}\n(синтаксис Lean: {best.move.tacticNote})"
  | none => logInfo m!"Не знайдено допустимого кроку з бази знань."

end Hints
