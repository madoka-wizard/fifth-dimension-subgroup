import GammaFour.MatrixLift
import GammaFour.TaharaBridge

namespace GammaFour

open Matrix

variable {G : Type*} [Group G]

def parameterU (C : TaharaData G) (P : TaharaParameters C.s C.t) :
    Matrix (Fin C.s) (Fin C.s) ℤ := fun i j =>
  (if hij : i < j then P.u (Tahara.StrictPair.mk i j hij) else 0) -
  (if hji : j < i then
    P.u (Tahara.StrictPair.mk j i hji) * (C.dRatio j i : ℤ) else 0)

def pairMatrix (C : TaharaData G) (P : TaharaParameters C.s C.t) :
    Matrix (Fin C.s) (Fin C.s) ℤ := fun i j => parameterU C P i j * (C.d j : ℤ)

theorem pairMatrix_upper (C : TaharaData G) (P : TaharaParameters C.s C.t)
    (i j : Fin C.s) (hij : i < j) :
    pairMatrix C P i j = (C.d j : ℤ) * P.u (Tahara.StrictPair.mk i j hij) := by
  simp [pairMatrix, parameterU, hij, not_lt_of_gt hij, mul_comm]

theorem pairMatrix_skew (C : TaharaData G) (P : TaharaParameters C.s C.t) :
    (pairMatrix C P).transpose = -pairMatrix C P := by
  have h (i j : Fin C.s) (hij : i < j) : pairMatrix C P j i = -pairMatrix C P i j := by
    have hd : (C.d i : ℤ) * (C.dRatio i j : ℤ) = C.d j := by
      exact_mod_cast C.d_mul_dRatio hij.le
    simp only [pairMatrix, parameterU, dif_pos hij, dif_neg (not_lt_of_gt hij),
      sub_zero, zero_sub]
    rw [← hd]
    ring
  ext i j
  change pairMatrix C P j i = -pairMatrix C P i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h i j hij
  · simp [pairMatrix, parameterU]
  · have hh := h j i hji
    omega

theorem T6_matrix (C : TaharaData G) (P : TaharaParameters C.s C.t)
    (hP : Satisfies C P) :
    parameterU C P * Matrix.of C.b +
      diagonal (fun i => (C.d i : ℤ)) * Matrix.of P.v +
      Matrix.of P.v' * diagonal (fun k => (C.e k : ℤ)) = 0 := by
  ext i k
  simpa [parameterU, Matrix.mul_apply, diagonal_apply, sub_mul, mul_sub,
    dite_mul, mul_dite, Finset.sum_sub_distrib, mul_comm, mul_left_comm, mul_assoc]
    using hP.t6 i k

/-- Lemma 50: construct the actual witness from the full Tahara conditions. -/
theorem liftWitness_exists (C : TaharaData G) (P : TaharaParameters C.s C.t)
    (hP : Satisfies C P) :
    Nonempty (LiftWitness (fun i => (C.d i : ℤ)) (fun k => (C.e k : ℤ))
      C.b (pairMatrix C P)) := by
  apply liftWitness_of_matrix_relations _ _ C.b P.v P.v' (parameterU C P) (pairMatrix C P)
  · intro i; have := C.d_ge_two i; omega
  · intro k; have := C.e_ge_two k; omega
  · exact pairMatrix_skew C P
  · ext i j; simp [pairMatrix]
  · exact T6_matrix C P hP
  · intro k
    simpa [Matrix.mul_apply, mul_comm] using hP.t14 k
  · intro k l hkl
    simpa [Matrix.mul_apply, mul_comm, add_comm] using hP.t15 k l hkl

end GammaFour
