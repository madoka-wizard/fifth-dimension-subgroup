import Tahara.FiniteSums
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace GammaFour

theorem zpow_sum {ι M : Type*} [CommGroup M] (x : M) (s : Finset ι) (a : ι → ℤ) :
    x ^ (∑ i ∈ s, a i) = ∏ i ∈ s, x ^ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, zpow_add, ih]

theorem sum_upper_pairs {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Tahara.StrictPair n → M) :
    (∑ i : Fin n, ∑ j : Fin n,
      if h : i < j then F (Tahara.StrictPair.mk i j h) else 0) = ∑ p, F p := by
  simp_rw [← Tahara.CyclicCoordinates.sum_strictPair_first]
  rw [Finset.sum_comm]
  simp

theorem prod_upper_pairs {n : ℕ} {M : Type*} [CommMonoid M]
    (F : Tahara.StrictPair n → M) :
    (∏ i : Fin n, ∏ j : Fin n,
      if h : i < j then F (Tahara.StrictPair.mk i j h) else 1) = ∏ p, F p :=
  @sum_upper_pairs n (Additive M) _ F

/-- Pair the two orientations of each commutator in an abelian target. -/
theorem alternating_product_pairs {n : ℕ} {M : Type*} [CommGroup M]
    (c : Fin n → Fin n → M) (hc : ∀ i j, c j i = (c i j)⁻¹)
    (hdiag : ∀ i, c i i = 1) (r : Fin n → Fin n → ℤ) :
    (∏ i, ∏ j, c i j ^ r i j) =
      ∏ p : Tahara.StrictPair n, c p.i p.j ^ (r p.i p.j - r p.j p.i) := by
  have entry (i j : Fin n) : c i j ^ r i j =
      (if i < j then c i j ^ r i j else 1) *
      (if j < i then (c j i ^ r i j)⁻¹ else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag]
    · rw [if_neg (not_lt_of_gt h), if_pos h, one_mul, hc i j, inv_zpow, inv_inv]
  have expanded : (∏ i, ∏ j, c i j ^ r i j) =
      ∏ i, ∏ j, (if i < j then c i j ^ r i j else 1) *
        (if j < i then (c j i ^ r i j)⁻¹ else 1) := by
    apply Finset.prod_congr rfl
    intro i _
    exact Finset.prod_congr rfl (fun j _ => entry i j)
  rw [expanded]
  simp_rw [Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j : Fin n =>
    if j < i then (c j i ^ r i j)⁻¹ else 1)]
  have hu := prod_upper_pairs (fun p : Tahara.StrictPair n => c p.i p.j ^ r p.i p.j)
  have hl := prod_upper_pairs (fun p : Tahara.StrictPair n => (c p.i p.j ^ r p.j p.i)⁻¹)
  simp only [Tahara.StrictPair.i, Tahara.StrictPair.j, Tahara.StrictPair.mk, dite_eq_ite] at hu hl
  rw [hu, hl, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  exact (zpow_sub _ _ _).symm

end GammaFour
