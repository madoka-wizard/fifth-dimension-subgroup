import GammaFour.IntegerDiagonalization
import Mathlib.Tactic

namespace GammaFour

open Matrix

/-- Diagonal case of §7.2. The decomposition already supplies a solution
to each pair equation, so no separate Bezout choice is necessary. -/
theorem alternating_diagonal_lift {n : Type*} [Fintype n] [LinearOrder n]
    (d : n → ℤ) (T A F : Matrix n n ℤ)
    (hskew : T.transpose = -T)
    (hT : T = A * diagonal d + diagonal d * F) :
    ∃ Z : Matrix n n ℤ, T = diagonal d * Z - Z.transpose * diagonal d := by
  let Z : Matrix n n ℤ := fun i j => if i < j then F i j else if j < i then -A j i else 0
  refine ⟨Z, ?_⟩
  have ht (i j : n) : T i j = A i j * d j + d i * F i j := by
    simpa using congrFun (congrFun hT i) j
  have hs (i j : n) : T j i = -T i j := by
    exact congrFun (congrFun hskew i) j
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [Z, hij, not_lt_of_gt hij, ht, mul_comm, add_comm]
  · have hii := hs i i
    have hi : T i i = 0 := by omega
    simp [Z, hi]
  · have hij := hs j i
    simp only [sub_apply, diagonal_mul, mul_diagonal, transpose_apply]
    dsimp [Z]
    rw [if_neg (not_lt_of_gt hji), if_pos hji, if_pos hji, hij, ht]
    ring

private theorem cancel_middle {M : Type*} [Monoid M] {a b : M} (h : a * b = 1) (x : M) :
    a * (b * x) = x := by rw [← mul_assoc, h, one_mul]

/-- The integral alternating lifting lemma (§7, lemma 47 of the plan).
No matrix is inverted merely because its determinant is nonzero. -/
theorem alternating_integer_lift {n : Type*} [Fintype n] [LinearOrder n]
    (P T A F : Matrix n n ℤ) (hP : P.det ≠ 0)
    (hskew : T.transpose = -T) (hT : T = A * P + P.transpose * F) :
    ∃ Z : Matrix n n ℤ, T = P.transpose * Z - Z.transpose * P := by
  obtain ⟨D⟩ := integerDiagonalization_exists P hP
  let T' := D.R.transpose * T * D.R
  let A' := D.R.transpose * A * D.invL
  let F' := D.invL.transpose * F * D.R
  have hLtrans : D.L.transpose * D.invL.transpose = 1 := by
    rw [← transpose_mul, D.left_invL, transpose_one]
  have hRtrans : D.invR.transpose * D.R.transpose = 1 := by
    rw [← transpose_mul, D.right_invR, transpose_one]
  have hskew' : T'.transpose = -T' := by
    simp only [T', transpose_mul, transpose_transpose, hskew, mul_neg, neg_mul, mul_assoc]
  have hT' : T' = A' * diagonal D.diagonal + diagonal D.diagonal * F' := by
    have hdtrans : diagonal D.diagonal = D.R.transpose * P.transpose * D.L.transpose := by
      rw [← transpose_mul, ← transpose_mul, ← mul_assoc, D.eq_diagonal, diagonal_transpose]
    rw [hdtrans]
    conv_rhs => lhs; rw [← hdtrans, ← D.eq_diagonal]
    simp only [T', A', F', hT, mul_add, add_mul, mul_assoc,
      cancel_middle D.left_invL, cancel_middle hLtrans]
  obtain ⟨Z', hZ'⟩ := alternating_diagonal_lift D.diagonal T' A' F' hskew' hT'
  refine ⟨D.L.transpose * Z' * D.invR, ?_⟩
  have ht : T = D.invR.transpose * T' * D.invR := by
    simp only [T', mul_assoc, cancel_middle hRtrans, D.right_invR, mul_one]
  rw [ht, hZ']
  conv_lhs => lhs; rhs; lhs; rw [← diagonal_transpose D.diagonal, ← D.eq_diagonal]
  rw [← D.eq_diagonal]
  simp only [transpose_mul, transpose_transpose, mul_sub, sub_mul, mul_assoc,
    cancel_middle hRtrans, D.right_invR, mul_one]

end GammaFour
