import Tahara.Certificate
import Tahara.CollectionCall
import Tahara.WeightedIdentities

/-!
# Certificate interface for collection

This file begins the algebraic specialization of the checked call relation.
It packages the exact five-branch interchange formula as a literal word
certificate and proves its evaluation and weight invariant.
-/

namespace Tahara

variable {G : Type*} [Group G]

/-- The five output branches `BA`, `Q`, `AQ`, `BQ`, and `BAQ`. -/
def interchangeCert (a b : G) : Certificate.Cert G :=
  let q := commR a b
  [(1, [b, a]), (1, [q]), (1, [a, q]), (1, [b, q]), (1, [b, a, q])]

/-- B1 as an exact finite certificate in the actual integral group ring. -/
theorem eval_interchangeCert (a b : G) :
    Certificate.eval (delta G) (interchangeCert a b) =
      delta G a * delta G b := by
  rw [delta_interchange]
  simp [interchangeCert, Certificate.eval, Certificate.evalWord]
  noncomm_ring

/-- B4: if the commutator correction has the sum of the two input weights,
none of the five interchange branches loses weight. -/
theorem minWeight_interchangeCert (letterWeight : G → ℕ) (a b : G)
    (hq : letterWeight a + letterWeight b ≤ letterWeight (commR a b)) :
    Certificate.MinWeight letterWeight (letterWeight a + letterWeight b)
      (interchangeCert a b) := by
  simp only [Certificate.MinWeight, Certificate.AllWords, interchangeCert,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro term (rfl | rfl | rfl | rfl | rfl)
  all_goals simp only [Certificate.weight, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  all_goals omega

end Tahara
