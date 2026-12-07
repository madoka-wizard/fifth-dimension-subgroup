import Tahara.GroupCalculus
import Mathlib.Tactic.NoncommRing

/-!
# Exact weighted identities in the integral group ring

Nothing in this file truncates an equality modulo `I^5`: the two main
formulas are literal equalities in `ℤ[G]`.  Weight membership is then a
corollary of the explicit augmentation-power API.
-/

namespace Tahara

variable {G : Type*} [Group G]

/-- Exact identity (7.1), in the paper's commutator convention. -/
theorem delta_commR (a b : G) :
    delta G (commR a b) =
      MonoidAlgebra.single (a⁻¹ * b⁻¹) 1 *
        (delta G a * delta G b - delta G b * delta G a) := by
  have hrearrange :
      delta G a * delta G b - delta G b * delta G a =
        delta G (a * b) - delta G (b * a) := by
    rw [delta_mul_delta, delta_mul_delta]
    abel
  rw [hrearrange, mul_sub, basis_mul_delta, basis_mul_delta]
  have hcomm : (a⁻¹ * b⁻¹) * (a * b) = commR a b := by
    simp only [commR]
    group
  have hone : (a⁻¹ * b⁻¹) * (b * a) = 1 := by group
  rw [hcomm, hone, delta_one]
  abel

theorem commR_weight {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a b : G}
    (ha : delta G a ∈ AugPow G p) (hb : delta G b ∈ AugPow G q) :
    delta G (commR a b) ∈ AugPow G (p + q) := by
  rw [AugPow_eq_positive G (by omega)] at ha hb ⊢
  have hab := mul_mem_positiveAugPow G ha hb
  have hba := mul_mem_positiveAugPow G hb ha
  have hba' : delta G b * delta G a ∈ positiveAugPow G (p + q) := by
    simpa [Nat.add_comm] using hba
  rw [delta_commR]
  exact basis_mul_mem_positiveAugPow G (a⁻¹ * b⁻¹) (by omega)
    (Submodule.sub_mem _ hab hba')

theorem group_mul_commR (a b : G) : a * b = b * a * commR a b := by
  simp only [commR]
  group

/-- Exact interchange identity (7.3). -/
theorem delta_interchange (a b : G) :
    delta G a * delta G b =
      delta G b * delta G a + delta G (commR a b) +
        delta G a * delta G (commR a b) +
        delta G b * delta G (commR a b) +
        delta G b * delta G a * delta G (commR a b) := by
  have hmul := delta_mul (G := G) (b * a) (commR a b)
  rw [← group_mul_commR] at hmul
  rw [delta_mul (G := G) b a] at hmul
  have hab := delta_mul (G := G) a b
  rw [hab] at hmul
  simp only [add_mul] at hmul
  abel_nf at hmul ⊢
  exact add_left_cancel (add_left_cancel hmul)

/-- Every lower-central element has at least its lower-central weight in the group ring. -/
theorem delta_gamma_mem (n : ℕ) {g : G} (hg : g ∈ gamma G n) :
    delta G g ∈ AugPow G n := by
  induction n using Nat.twoStepInduction generalizing g with
  | zero => simp [AugPow]
  | one => exact delta_mem_AugPow_one G g
  | more n _ ih =>
      rw [gamma_succ_succ] at hg
      let D := dimensionSubgroup G (n + 2) (by omega)
      have hcomm : ⁅gamma G (n + 1), (⊤ : Subgroup G)⁆ ≤ D := by
        rw [Subgroup.commutator_le]
        intro a ha b _hb
        change delta G ⁅a, b⁆ ∈ AugPow G (n + 2)
        have haInv : delta G a⁻¹ ∈ AugPow G (n + 1) :=
          delta_inv_mem_AugPow G (by omega) (ih ha)
        have hbInv : delta G b⁻¹ ∈ AugPow G 1 := delta_mem_AugPow_one G b⁻¹
        have hw := commR_weight (G := G) (p := n + 1) (q := 1)
          (by omega) (by omega) haInv hbInv
        have heq : commR a⁻¹ b⁻¹ = ⁅a, b⁆ := by
          simpa using commR_eq_mathlib a⁻¹ b⁻¹
        simpa [heq, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hw
      exact hcomm hg

end Tahara
