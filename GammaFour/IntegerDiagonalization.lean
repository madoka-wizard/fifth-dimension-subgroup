import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

namespace GammaFour

open Matrix Module

/-- Integral changes of basis. Both inverse equations are recorded; mere
nonzero determinant would not justify division over the integers. -/
structure IntegralDiagonalization {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℤ) where
  L : Matrix n n ℤ
  R : Matrix n n ℤ
  invL : Matrix n n ℤ
  invR : Matrix n n ℤ
  left_invL : invL * L = 1
  right_invL : L * invL = 1
  left_invR : invR * R = 1
  right_invR : R * invR = 1
  diagonal : n → ℤ
  eq_diagonal : L * P * R = Matrix.diagonal diagonal

theorem integerDiagonalization_exists {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℤ) (hP : P.det ≠ 0) : Nonempty (IntegralDiagonalization P) := by
  let f : (n → ℤ) →ₗ[ℤ] (n → ℤ) := Matrix.toLin' P
  have hf : Function.Injective f := by
    intro x y hxy
    have h := congrArg (fun v => P.adjugate *ᵥ v) hxy
    change P.adjugate *ᵥ (P *ᵥ x) = P.adjugate *ᵥ (P *ᵥ y) at h
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h
    ext i
    exact mul_left_cancel₀ hP (congrFun h i)
  let E : (n → ℤ) ≃ₗ[ℤ] LinearMap.range f := LinearEquiv.ofInjective f hf
  let std := Pi.basisFun ℤ n
  obtain ⟨target, diagonal, source, hdiag⟩ :=
    (LinearMap.range f).exists_smith_normal_form_of_rank_eq std
      (LinearMap.finrank_range_of_inj hf)
  let domain := source.map E.symm
  refine ⟨{
    L := target.toMatrix std
    R := std.toMatrix domain
    invL := std.toMatrix target
    invR := domain.toMatrix std
    left_invL := std.toMatrix_mul_toMatrix_flip target
    right_invL := target.toMatrix_mul_toMatrix_flip std
    left_invR := domain.toMatrix_mul_toMatrix_flip std
    right_invR := std.toMatrix_mul_toMatrix_flip domain
    diagonal := diagonal
    eq_diagonal := ?_ }⟩
  have hmatrix : LinearMap.toMatrix std std f = P := by
    exact LinearMap.toMatrix'_toLin' P
  rw [← hmatrix, basis_toMatrix_mul_linearMap_toMatrix,
    linearMap_toMatrix_mul_basis_toMatrix]
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hfj : f (domain j) = (source j : n → ℤ) := by
    exact congrArg Subtype.val (E.apply_symm_apply (source j))
  rw [hfj, hdiag, map_smul]
  by_cases hij : i = j
  · subst j; simp
  · simp [hij]

end GammaFour
