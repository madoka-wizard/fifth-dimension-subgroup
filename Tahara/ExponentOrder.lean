import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.PiLex

/-!
# Lexicographic order on finite exponent vectors

The first coordinate is the most significant one.  In particular, once an
earlier coordinate decreases, all later coordinates may grow arbitrarily.
This is the order required by contextual full-power reduction; neither the
pointwise order nor the sum of exponents has that property.
-/

namespace Tahara

/-- Exponent vectors for an ordered family of `m` letters. -/
abbrev Exponent (m : ℕ) := Fin m → ℕ

/-- First-coordinate-most-significant strict lexicographic order. -/
def ExponentLT {m : ℕ} (smaller larger : Exponent m) : Prop :=
  Pi.Lex (· < ·) (· < ·) smaller larger

theorem exponentLT_iff {m : ℕ} {smaller larger : Exponent m} :
    ExponentLT smaller larger ↔
      ∃ j, (∀ i, i < j → smaller i = larger i) ∧ smaller j < larger j :=
  Iff.rfl

/-- C1: finite lexicographic exponent order is well founded, also for `m = 0`. -/
theorem exponentLT_wellFounded (m : ℕ) :
    WellFounded (@ExponentLT m) := by
  exact Pi.Lex.wellFounded (· < ·) (fun _ => wellFounded_lt)

/-- The dimension-zero relation is literally empty. -/
theorem not_exponentLT_zero (smaller larger : Exponent 0) :
    ¬ ExponentLT smaller larger := by
  rintro ⟨j, _⟩
  exact Fin.elim0 j

/-- C2: equality before one strictly decreased coordinate proves a lexicographic
decrease.  There is intentionally no hypothesis on any later coordinate. -/
theorem exponentLT_of_first_changed {m : ℕ} {smaller larger : Exponent m}
    (j : Fin m) (hbefore : ∀ i, i < j → smaller i = larger i)
    (hat : smaller j < larger j) :
    ExponentLT smaller larger :=
  ⟨j, hbefore, hat⟩

/-- A convenient variant when the prefix is known pointwise through `≤ j`. -/
theorem exponentLT_of_eq_before {m : ℕ} {smaller larger : Exponent m}
    {j : Fin m} (hbefore : ∀ i, i < j → smaller i = larger i)
    (hat : smaller j < larger j) :
    ExponentLT smaller larger :=
  exponentLT_of_first_changed j hbefore hat

/-- Well-founded induction in the exact orientation used by exponent reduction. -/
theorem exponentLT_induction {m : ℕ} {P : Exponent m → Prop}
    (step : ∀ current, (∀ smaller, ExponentLT smaller current → P smaller) → P current) :
    ∀ current, P current := by
  intro current
  exact (exponentLT_wellFounded m).induction current step

end Tahara
