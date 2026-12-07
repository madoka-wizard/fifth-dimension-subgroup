import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GammaFour

/-- Exact arithmetic interface of equations (9.8)--(9.9). It is data to be
constructed, never an implicit assumption on the group or its coordinates. -/
structure LiftWitness {s t : ℕ} (d : Fin s → ℤ) (e : Fin t → ℤ)
    (b : Matrix (Fin s) (Fin t) ℤ) (N : Matrix (Fin s) (Fin s) ℤ) where
  a : Matrix (Fin s) (Fin s) ℤ
  chi : Matrix (Fin s) (Fin t) ℤ
  pair : ∀ i j, d i * a i j - d j * a j i = N i j
  column : ∀ i k, Int.ModEq (e k) (∑ j, b j k * a j i) (d i * chi i k)

/-- The additional conclusion required for the 2-primary case. -/
def LiftWitness.EvenBlocks {s t : ℕ} {d : Fin s → ℤ} {e : Fin t → ℤ}
    {b : Matrix (Fin s) (Fin t) ℤ} {N : Matrix (Fin s) (Fin s) ℤ}
    (W : LiftWitness d e b N) : Prop :=
  ∀ i j, d i = d j → 2 ∣ W.a i j

end GammaFour
