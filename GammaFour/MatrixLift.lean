import GammaFour.AlternatingLift
import GammaFour.LiftWitness
import Mathlib.Data.Matrix.Block

namespace GammaFour

open Matrix

/-- Form the skew matrix `J` of §8 with exact integer quotients. -/
theorem skew_remainder_exists {t : ℕ} (e : Fin t → ℤ) (mu : Matrix (Fin t) (Fin t) ℤ)
    (hdiag : ∀ k, e k ∣ mu k k)
    (hpair : ∀ k l, k < l → e k ∣ mu k l + mu l k) :
    ∃ W : Matrix (Fin t) (Fin t) ℤ,
      (mu - W * diagonal e).transpose = -(mu - W * diagonal e) := by
  let W : Matrix (Fin t) (Fin t) ℤ := fun k l =>
    if k = l then mu k k / e k else if l < k then (mu k l + mu l k) / e l else 0
  refine ⟨W, ?_⟩
  ext k l
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hd : e k ∣ mu l k + mu k l := by simpa [add_comm] using hpair k l hkl
    simp [W, ne_of_lt hkl, ne_of_gt hkl, hkl, not_lt_of_gt hkl,
      Int.ediv_mul_cancel hd]
  · simp [W, Int.ediv_mul_cancel (hdiag k)]
  · have hd : e l ∣ mu k l + mu l k := by simpa [add_comm] using hpair l k hlk
    simp [W, ne_of_lt hlk, ne_of_gt hlk, hlk, not_lt_of_gt hlk,
      Int.ediv_mul_cancel hd]

set_option maxHeartbeats 400000 in
/-- Matrix form of §§8--9. Inputs are precisely the matrix equations from
T6, T14, T15 and the skew extension of the pair coefficients. -/
theorem liftWitness_of_matrix_relations {s t : ℕ}
    (d : Fin s → ℤ) (e : Fin t → ℤ)
    (b V V' : Matrix (Fin s) (Fin t) ℤ) (U N : Matrix (Fin s) (Fin s) ℤ)
    (hd : ∀ i, d i ≠ 0) (he : ∀ k, e k ≠ 0)
    (hN : N.transpose = -N) (hUD : U * diagonal d = N)
    (hT6 : U * b + diagonal d * V + V' * diagonal e = 0)
    (hT14 : ∀ k, e k ∣ (b.transpose * V) k k)
    (hT15 : ∀ k l, k < l → e k ∣ (b.transpose * V) k l + (b.transpose * V) l k) :
    Nonempty (LiftWitness d e b N) := by
  let dec : DecidableEq (Fin s ⊕ Fin t) := inferInstance
  let ord := LinearOrder.lift' (Fintype.equivFin (Fin s ⊕ Fin t))
    (Fintype.equivFin _).injective
  letI : LinearOrder (Fin s ⊕ Fin t) :=
    { ord with
      toDecidableEq := dec
      compare_eq_compareOfLessAndEq := by
        have hdec : dec = ord.toDecidableEq := Subsingleton.elim _ _
        rw [hdec]
        exact ord.compare_eq_compareOfLessAndEq }
  obtain ⟨W, hW⟩ := skew_remainder_exists e (b.transpose * V) hT14 hT15
  let J := b.transpose * V - W * diagonal e
  let P := fromBlocks (diagonal d) (-b) (0 : Matrix (Fin t) (Fin s) ℤ) (diagonal e)
  let T := fromBlocks N (0 : Matrix (Fin s) (Fin t) ℤ) 0 J
  let A := fromBlocks U (-V') (0 : Matrix (Fin t) (Fin s) ℤ) (-W)
  let F := fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) (-V) 0 (0 : Matrix (Fin t) (Fin t) ℤ)
  have hP : P.det ≠ 0 := by
    simp only [P, det_fromBlocks_zero₂₁, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))
      (Finset.prod_ne_zero_iff.mpr (fun k _ => he k))
  have hskew : T.transpose = -T := by
    simpa only [T, fromBlocks_transpose, fromBlocks_neg, transpose_zero, neg_zero,
      hN] using congrArg (fun X => fromBlocks (-N) (0 : Matrix (Fin s) (Fin t) ℤ) 0 X) hW
  have hrelation : T = A * P + P.transpose * F := by
    have hupper : -(U * b) - V' * diagonal e - diagonal d * V = 0 := by
      calc
        _ = -(U * b + diagonal d * V + V' * diagonal e) := by abel
        _ = 0 := by rw [hT6, neg_zero]
    dsimp [T, A, P, F, J]
    simp only [fromBlocks_multiply, fromBlocks_transpose, diagonal_transpose,
      transpose_zero, transpose_neg, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, fromBlocks_add, hUD]
    congr 1
    · exact hupper.symm
    · abel
  obtain ⟨Z, hZ⟩ := alternating_integer_lift P T A F hP hskew hrelation
  refine ⟨{
    a := fun i j => Z (.inl i) (.inl j)
    chi := fun i k => -Z (.inl i) (.inr k)
    pair := ?_
    column := ?_ }⟩
  · intro i j
    have h := congrFun (congrFun hZ (.inl i)) (.inl j)
    simpa [T, P, Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, mul_comm] using h.symm
  · intro i k
    have h := congrFun (congrFun hZ (.inl i)) (.inr k)
    simp [T, P, Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, mul_comm,
      Finset.sum_neg_distrib] at h
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-Z (.inr k) (.inl i), ?_⟩
    dsimp
    linarith

end GammaFour
