import Lean
import LeanHints.Defs

/-!
# База знань: генератор типових кроків доведення

Кроки не зашиті під одну теорему: їх породжують правила з поточного стану доведення.

* для кожної умови `h : Odd x` / `h : Even x` — розкрити означення, дістати свідка (`obtain`),
  записати остачу від ділення на 2;
* для умови вигляду `∃ …` — дістати свідка;
* для цілі `Even e` / `Odd e` — вказати число r (у стратегії «через означення» і «через остачі»)
  або закрити ціль автоматично;
* для арифметичної цілі — лише завершити тактикою `omega` (кроки з умовами тут були б обхідним шляхом).

Кожен крок розмічено методом, стратегією, навідним питанням і підказкою щодо синтаксису.
-/

open Lean Meta

namespace Hints

structure Move where
  id         : String
  tactic     : String
  method     : String
  strategy   : String
  hint       : String
  tacticNote : String
  /-- Рівень елементарності кроку (1 — найпростіший). Використовується для розв'язання нічиїх:
  за рівних оцінок пропонується елементарніший крок. -/
  level      : Nat := 2
  deriving Inhabited

/-- Усі методи, які знає система. -/
def allMethods : List String := ["definition", "modular", "automation"]

/-- Чи є вираз числовим літералом `n` (для `Int`/`Nat`: `OfNat.ofNat _ n _`). -/
def isNumLit (n : Nat) (e : Expr) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).rawNatLit? == some n

/-- Вид твердження про парність: `Odd`, `Even`, `exists` або нічого (для умов). -/
def parityKind? (t : Expr) : Option String :=
  match t.getAppFn.constName? with
  | some n =>
    if n == ``Hints.Odd then some "Odd"
    else if n == ``Hints.Even then some "Even"
    else if n == ``Exists then some "exists"
    else none
  | none => none

/-- Розпізнавання цілі про парність разом із виразом `e`, зокрема в розкритому вигляді:
`∃ r, e = r + r` — це `Even e`, а `∃ k, e = 2 * k + 1` — це `Odd e`
(такою ціль стає після `unfold Hints.Even` / `unfold Hints.Odd`). -/
def goalParity? (t : Expr) : Option (String × Expr) :=
  match t.getAppFn.constName? with
  | some n =>
    if n == ``Hints.Odd then some ("Odd", t.appArg!)
    else if n == ``Hints.Even then some ("Even", t.appArg!)
    else if n == ``Exists && t.getAppNumArgs == 2 then
      match t.appArg! with
      | .lam _ _ body _ =>
        if body.isAppOfArity ``Eq 3 then
          let lhs := body.getArg! 1
          let rhs := body.getArg! 2
          if lhs.hasLooseBVars then none
          else if rhs.isAppOfArity ``HAdd.hAdd 6 then
            let x := rhs.getArg! 4
            let y := rhs.getArg! 5
            if x == .bvar 0 && y == .bvar 0 then some ("Even", lhs)
            else if isNumLit 1 y && x.isAppOfArity ``HMul.hMul 6 &&
                    isNumLit 2 (x.getArg! 4) && x.getArg! 5 == .bvar 0 then some ("Odd", lhs)
            else none
          else none
        else none
      | _ => none
    else none
  | none => none

def kindUa : String → String
  | "Odd" => "непарне"
  | "Even" => "парне"
  | _ => ""

/-- Перше ім'я з `pool`, якого ще немає в контексті. -/
def fresh (used : List String) (pool : List String) : String :=
  match pool.find? (fun n => !used.contains n) with
  | some n => n
  | none => "x" ++ toString used.length

/-- Кроки, які породжує одна умова контексту. -/
def hypMoves (used : List String) (h kind x : String) : List Move :=
  let v := fresh used ["k", "m", "n", "p", "q", "t", "s"]
  let hv := fresh used ["h" ++ v, "h" ++ v ++ "'"]
  let obtain : Move := {
    id := s!"def_obtain_{h}", tactic := s!"obtain ⟨{v}, {hv}⟩ := {h}",
    method := "definition", strategy := "definition",
    hint := match kind with
      | "Odd" => s!"Умова {h} каже, що {x} = 2·{v} + 1 для деякого цілого {v}. Як дістати це {v} з умови?"
      | "Even" => s!"Умова {h} каже, що {x} = {v} + {v} для деякого цілого {v}. Дістань це {v} з умови."
      | _ => s!"Умова {h} стверджує, що деяке число існує. Дістань із неї це число та рівність.",
    tacticNote := s!"obtain ⟨{v}, {hv}⟩ := {h}" }
  if kind == "exists" then [obtain] else
  let r := if kind == "Odd" then "1" else "0"
  let hm := fresh used [h ++ "2", h ++ "_mod"]
  let unfold : Move := {
    id := s!"def_unfold_{h}", tactic := s!"unfold Hints.{kind} at {h}",
    method := "definition", strategy := "definition",
    hint := s!"Що саме означає «{x} {kindUa kind}»? Розкрий означення в умові {h}.",
    tacticNote := s!"unfold Hints.{kind} at {h}", level := 1 }
  let modular : Move := {
    id := s!"mod_{h}",
    tactic := s!"(fail_if_success have : ({x}) % 2 = {r} := by assumption); have {hm} : ({x}) % 2 = {r} := by omega",
    method := "modular", strategy := "modular",
    hint := s!"Яку остачу дає {x} при діленні на 2? Запиши це як окремий факт.",
    tacticNote := s!"have {hm} : ({x}) % 2 = {r} := by omega" }
  [unfold, obtain, modular]

/-- Число-свідок, яке гарантовано підходить, якщо ціль істинна. -/
def witness (kind e : String) : String :=
  if kind == "Even" then s!"({e}) / 2" else s!"({e} - 1) / 2"

/-- Кроки, які породжує ціль. -/
def goalMoves (kind? : Option String) (e : String) : List Move :=
  match kind? with
  | some "Even" | some "Odd" =>
    let kind := kind?.getD ""
    let w := witness kind e
    let shape := if kind == "Even" then s!"{e} = r + r" else s!"{e} = 2·r + 1"
    [ { id := "def_witness", tactic := s!"refine ⟨{w}, ?_⟩",
        method := "definition", strategy := "definition",
        hint := s!"Треба довести, що {e} {kindUa kind}, тобто знайти r, для якого {shape}. Вирази r через уже введені змінні.",
        tacticNote := "refine ⟨r, ?_⟩   -- замість r підстав свій вираз", level := 3 },
      { id := "mod_witness", tactic := s!"refine ⟨{w}, ?_⟩",
        method := "modular", strategy := "modular",
        hint := s!"Остачі вже відомі. Візьми r = {w} — тоді залишиться лише перевірити рівність {shape}.",
        tacticNote := s!"refine ⟨{w}, ?_⟩", level := 3 },
      { id := "auto_close", tactic := s!"exact ⟨{w}, by omega⟩",
        method := "automation", strategy := "any",
        hint := s!"Цю ціль можна закрити одразу: візьми r = {w}, а решту перевірить omega.",
        tacticNote := s!"exact ⟨{w}, by omega⟩", level := 4 } ]
  | _ =>
    [ { id := "finish_omega", tactic := "omega",
        method := "automation", strategy := "any",
        hint := "Залишилась рівність або нерівність із цілими числами. Розкрий дужки й порівняй обидві частини — або доручи це тактиці omega.",
        tacticNote := "omega", level := 4 } ]

/-- Тактика-«розв'язувач»: свідок, який гарантовано підходить, якщо ціль істинна, і omega.
Успіх доводить, що ціль досяжна. Невдача сама по собі НЕ означає хибності цілі:
реалізація omega в Lean не містить «темних» і «сірих» тіней і тому не є повною процедурою. -/
def solverTactic (kind? : Option String) (e : String) : String :=
  match kind? with
  | some "Even" | some "Odd" => s!"exact ⟨{witness (kind?.getD "") e}, by omega⟩"
  | _ => "omega"

/-- Тактика-«спростувач» для цілі `¬ G`. Якщо вона спрацьовує, хибність цілі ДОВЕДЕНО в Lean
(omega коректна, тож її успіх надійний) — це і є сертифікований глухий кут. -/
def refuterTactic (kind? : Option String) : String :=
  match kind? with
  | some "Even" | some "Odd" => "intro ⟨_r, _hr⟩; omega"
  | _ => "intro _h; omega"

/-- Усі кроки-кандидати для головної цілі. -/
def generateMoves (g : MVarId) : MetaM (List Move × String × String) := g.withContext do
  let mut used : List String := []
  let mut hyps : List (String × String × String) := []
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.userName.hasMacroScopes then continue
    used := d.userName.toString :: used
    let t := (← instantiateMVars d.type).cleanupAnnotations
    if let some k := parityKind? t then
      let x ← if k == "exists" then pure "" else do pure (toString (← ppExpr t.appArg!))
      hyps := hyps ++ [(d.userName.toString, k, x)]
  let gt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let gp := goalParity? gt
  let gk := gp.map (·.1)
  let e ← match gp with
    | some (_, ex) => do pure (toString (← ppExpr ex))
    | none => pure ""
  -- Для арифметичної цілі кроки з умовами — обхідний шлях: omega сама використовує умови
  -- (зокрема вигляду «існує»), тож доречний лише завершальний крок.
  let isParityGoal := gk == some "Even" || gk == some "Odd"
  let hm := if isParityGoal then hyps.foldl (fun acc (h, k, x) => acc ++ hypMoves used h k x) [] else []
  let ordered := hm.filter (·.id.startsWith "def_unfold") ++ hm.filter (·.id.startsWith "def_obtain")
    ++ hm.filter (·.id.startsWith "mod_")
  return (ordered ++ goalMoves gk e, solverTactic gk e, refuterTactic gk)

end Hints
