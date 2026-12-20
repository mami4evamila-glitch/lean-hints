/-!
# Означення парності

Власні означення без Mathlib, щоб проєкт був легким і студент бачив означення явно.
-/
namespace Hints

/-- Число `n` непарне, якщо існує `k`, таке що `n = 2k + 1`. -/
@[reducible] def Odd (n : Int) : Prop := ∃ k, n = 2 * k + 1

/-- Число `n` парне, якщо існує `r`, таке що `n = r + r`. -/
@[reducible] def Even (n : Int) : Prop := ∃ r, n = r + r

end Hints
