import LeanHints
open Hints

/-! Демо: виклич `recommend` у будь-якому місці доведення, щоб отримати підказку.
Аргумент — список методів, які студент уже опанував. -/

theorem odd_add_odd (a b : Int) (ha : Odd a) (hb : Odd b) : Even (a + b) := by
  recommend "definition"
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  recommend "definition"
  refine ⟨k + m + 1, ?_⟩
  recommend
  omega

theorem odd_add_even (a b : Int) (ha : Odd a) (hb : Even b) : Odd (a + b) := by
  recommend "modular"
  have ha2 : a % 2 = 1 := by omega
  have hb2 : b % 2 = 0 := by omega
  recommend "modular"
  exact ⟨(a + b - 1) / 2, by omega⟩

example (a b : Int) (ha : Odd a) (hb : Odd b) : Even (a + b) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨k + m, ?_⟩
  recommend   -- глухий кут: r = k + m не підходить
  sorry
