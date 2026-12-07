import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

namespace GammaFour

/-- Termination kernel for §10.3. The state type can include integer lift
witnesses and invariants on already processed blocks. Both permitted steps
must produce a state of that same type, so those invariants cannot be lost.

The measure counts nonzero rows, not nonzero entries. This proves termination
for any finite block, including the empty block. The state and the two steps are instantiated for integer lift witnesses
and all order blocks in `EvenLift`. -/
theorem symmetric_elimination {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (S : X → Matrix ι ι (ZMod 2))
    (symmetric : ∀ x i j, S x i j = S x j i)
    (diagonalStep : ∀ x p, S x p p = 1 →
      ∃ y, ∀ i j, S y i j = S x i j - S x i p * S x j p)
    (offDiagonalStep : ∀ x p q, S x p p = 0 → S x q q = 0 → S x p q = 1 →
      ∃ y, ∀ i j, S y i j =
        S x i j - (S x i p * S x j q + S x i q * S x j p))
    (initial : X) : ∃ finalState, ∀ i j, S finalState i j = 0 := by
  classical
  let active (x : X) := Finset.univ.filter (fun i => ∃ j, S x i j ≠ 0)
  have mem_active (x : X) (i : ι) : i ∈ active x ↔ ∃ j, S x i j ≠ 0 := by
    simp [active]
  have nonzero_eq_one (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
    fin_cases z <;> simp_all
  suffices ∀ k, ∀ x, (active x).card = k → ∃ y, ∀ i j, S y i j = 0 from
    this _ initial rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hk
    by_cases hz : ∀ i j, S x i j = 0
    · exact ⟨x, hz⟩
    have descend (y : X) (p : ι) (hp : p ∈ active x)
        (hzero : ∀ j, S y p j = 0)
        (hkeep : ∀ i, (∀ j, S x i j = 0) → ∀ j, S y i j = 0) :
        ∃ z, ∀ i j, S z i j = 0 := by
      have hsub : active y ⊆ (active x).erase p := by
        intro i hi
        obtain ⟨j, hj⟩ := (mem_active y i).mp hi
        apply Finset.mem_erase.mpr
        constructor
        · intro hip
          subst i
          exact hj (hzero j)
        · rw [mem_active]
          by_contra hn
          push_neg at hn
          exact hj (hkeep i hn j)
      have hlt : (active y).card < k := by
        rw [← hk]
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hp)
      exact ih _ hlt y rfl
    by_cases hd : ∃ p, S x p p ≠ 0
    · obtain ⟨p, hp⟩ := hd
      have hpp := nonzero_eq_one _ hp
      obtain ⟨y, hy⟩ := diagonalStep x p hpp
      apply descend y p ((mem_active x p).mpr ⟨p, hp⟩)
      · intro j
        rw [hy, hpp, one_mul, symmetric x p j, sub_self]
      · intro i hi j
        rw [hy, hi j, hi p, zero_mul, sub_zero]
    · have hdiag : ∀ p, S x p p = 0 := by simpa using hd
      push_neg at hz
      obtain ⟨p, q, hpq⟩ := hz
      have hpq' := nonzero_eq_one _ hpq
      obtain ⟨y, hy⟩ := offDiagonalStep x p q (hdiag p) (hdiag q) hpq'
      apply descend y p ((mem_active x p).mpr ⟨q, hpq⟩)
      · intro j
        rw [hy, hdiag p, hpq', zero_mul, one_mul, zero_add, symmetric x p j, sub_self]
      · intro i hi j
        rw [hy, hi j, hi p, hi q, zero_mul, zero_mul, zero_add, sub_zero]

end GammaFour
