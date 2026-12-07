import Tahara.Certificate
import Tahara.ExponentOrder
import Tahara.GroupRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel

/-!
# Exact full-power reduction

This file isolates the universal binomial identity used in C3.  It is proved
in an arbitrary (possibly noncommutative) ring; only `1` and the selected
element have to commute, which is automatic.
-/

namespace Tahara

open scoped BigOperators

/-- The binomial terms with exponents `1, ..., m - 1`, represented by the
shifted range `k = 0, ..., m - 2`. -/
def lowerBinomial {R : Type*} [Ring R] (B : R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m - 1), ((m.choose (k + 1) : ℕ) : ℤ) • B ^ (k + 1)

/-- Literal certificate for the lower binomial terms. -/
noncomputable def lowerBinomialCert {Letter : Type*} (letter : Letter) (m : ℕ) :
    Certificate.Cert Letter :=
  (Finset.range (m - 1)).toList.map fun k =>
    (((m.choose (k + 1) : ℕ) : ℤ), List.replicate (k + 1) letter)

/-- The genuinely nonlinear lower-binomial terms, with exponents
`2, ..., m - 1`. -/
def nonlinearLowerBinomial {R : Type*} [Ring R] (B : R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m - 2), ((m.choose (k + 2) : ℕ) : ℤ) • B ^ (k + 2)

noncomputable def nonlinearLowerBinomialCert {Letter : Type*}
    (letter : Letter) (m : ℕ) : Certificate.Cert Letter :=
  (Finset.range (m - 2)).toList.map fun k =>
    (((m.choose (k + 2) : ℕ) : ℤ), List.replicate (k + 2) letter)

@[simp]
theorem eval_nonlinearLowerBinomialCert [Ring R] (letterValue : Letter → R)
    (letter : Letter) (m : ℕ) :
    Certificate.eval letterValue (nonlinearLowerBinomialCert letter m) =
      nonlinearLowerBinomial (letterValue letter) m := by
  simp [nonlinearLowerBinomialCert, nonlinearLowerBinomial,
    Certificate.eval, Certificate.evalWord]

theorem minWeight_nonlinearLowerBinomialCert (letterWeight : Letter → ℕ)
    (letter : Letter) (m : ℕ) :
    Certificate.MinWeight letterWeight (2 * letterWeight letter)
      (nonlinearLowerBinomialCert letter m) := by
  intro term hterm
  simp only [nonlinearLowerBinomialCert, List.mem_map] at hterm
  rcases hterm with ⟨k, _hk, rfl⟩
  simp only [Certificate.weight, List.map_replicate, List.sum_replicate]
  have hk : 2 ≤ k + 2 := by omega
  exact Nat.mul_le_mul_right (letterWeight letter) hk

theorem lowerBinomial_eq_linear_add_nonlinear {R : Type*} [Ring R]
    (B : R) {m : ℕ} (hm : 2 ≤ m) :
    lowerBinomial B m = (m : ℤ) • B + nonlinearLowerBinomial B m := by
  unfold lowerBinomial nonlinearLowerBinomial
  have hsplit : m - 1 = (m - 2) + 1 := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_succ']
  simp [Nat.add_assoc]
  abel

@[simp]
theorem eval_lowerBinomialCert [Ring R] (letterValue : Letter → R)
    (letter : Letter) (m : ℕ) :
    Certificate.eval letterValue (lowerBinomialCert letter m) =
      lowerBinomial (letterValue letter) m := by
  simp [lowerBinomialCert, lowerBinomial, Certificate.eval, Certificate.evalWord]

/-- Every lower binomial word still contains at least one selected letter. -/
theorem minWeight_lowerBinomialCert (letterWeight : Letter → ℕ)
    (letter : Letter) (m : ℕ) :
    Certificate.MinWeight letterWeight (letterWeight letter)
      (lowerBinomialCert letter m) := by
  intro term hterm
  simp only [lowerBinomialCert, List.mem_map] at hterm
  rcases hterm with ⟨k, hk, rfl⟩
  simp only [Certificate.weight, List.map_replicate, List.sum_replicate]
  have hkpos : 1 ≤ k + 1 := by omega
  exact Nat.le_mul_of_pos_left _ hkpos

/-- C3 in a universal ring form. -/
theorem fullPower_eq [Ring R] (B : R) {m : ℕ} (hm : 1 ≤ m) :
    B ^ m = ((1 + B) ^ m - 1) - lowerBinomial B m := by
  let f : ℕ → R := fun h => ((m.choose h : ℕ) : ℤ) • B ^ h
  have hbinomial : (1 + B) ^ m = ∑ h ∈ Finset.range (m + 1), f h := by
    have h := (Commute.one_right B).add_pow m
    rw [add_comm] at h
    simpa only [f, one_pow, mul_one, Nat.cast_ofNat, Int.ofNat_eq_coe,
      Int.cast_natCast, natCast_zsmul, nsmul_eq_mul, Nat.cast_comm] using h
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  rw [Finset.sum_range_succ] at hbinomial
  have hsplit : (∑ h ∈ Finset.range m, f h) =
      f 0 + ∑ k ∈ Finset.range (m - 1), f (k + 1) := by
    conv_lhs => rw [hm_eq, Finset.sum_range_succ']
    abel
  have hfzero : f 0 = 1 := by simp [f]
  have hflast : f m = B ^ m := by simp [f]
  rw [hsplit, hfzero, hflast] at hbinomial
  change B ^ m = ((1 + B) ^ m - 1) -
    ∑ k ∈ Finset.range (m - 1), f (k + 1)
  rw [hbinomial]
  abel

/-- In the integral group ring, the nonconstant part of `(1 + δ(b))^m` is
exactly `δ(b^m)`. -/
theorem one_add_delta_pow_sub_one {G : Type*} [Group G] (b : G) (m : ℕ) :
    (1 + delta G b) ^ m - 1 = delta G (b ^ m) := by
  have hone : (1 : ZG G) + delta G b = MonoidAlgebra.single b 1 := by
    simp [delta, MonoidAlgebra.one_def]
  rw [hone]
  simp [delta, MonoidAlgebra.one_def]

/-- C3 specialized to group differences. -/
theorem delta_pow_eq_power_delta_sub_lower {G : Type*} [Group G]
    (b : G) {m : ℕ} (hm : 1 ≤ m) :
    delta G b ^ m = delta G (b ^ m) - lowerBinomial (delta G b) m := by
  rw [fullPower_eq (delta G b) hm, one_add_delta_pow_sub_one]

/-- C3 with its lower terms exposed as a checked finite certificate. -/
theorem delta_pow_eq_power_delta_sub_certificate {G : Type*} [Group G]
    (b : G) {m : ℕ} (hm : 1 ≤ m) :
    delta G b ^ m = delta G (b ^ m) -
      Certificate.eval (delta G) (lowerBinomialCert b m) := by
  rw [eval_lowerBinomialCert, delta_pow_eq_power_delta_sub_lower b hm]

end Tahara
