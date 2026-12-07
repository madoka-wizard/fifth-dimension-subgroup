import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace GammaFour

/-- The integral binomial coefficient for every integer, including negative
exponents. It must not be replaced by natural subtraction. -/
def B2 (n : ℤ) : ℤ := n * (n - 1) / 2

theorem two_dvd_mul_pred (n : ℤ) : 2 ∣ n * (n - 1) := by
  exact (Int.even_mul_pred_self n).two_dvd

theorem B2_two_mul (n : ℤ) : 2 * B2 n = n * (n - 1) :=
  Int.mul_ediv_cancel' (two_dvd_mul_pred n)

@[simp] theorem B2_zero : B2 0 = 0 := rfl
@[simp] theorem B2_one : B2 1 = 0 := rfl

theorem B2_succ (n : ℤ) : B2 (n + 1) = B2 n + n := by
  have h := B2_two_mul n
  have h' := B2_two_mul (n + 1)
  nlinarith

theorem B2_mul (k d : ℤ) : B2 (k * d) = k * B2 d + d ^ 2 * B2 k := by
  have h := B2_two_mul (k * d)
  have hd := B2_two_mul d
  have hk := B2_two_mul k
  nlinarith [congrArg (fun x : ℤ => k * x) hd,
    congrArg (fun x : ℤ => d ^ 2 * x) hk]

theorem B2_natCast (n : ℕ) : B2 (n : ℤ) = (n.choose 2 : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, B2_succ, ih, Nat.choose_succ_succ]
    simp [Nat.choose_one_right, add_comm]

theorem odd_order_dvd_B2 {d : ℤ} (hd : Odd d) : d ∣ B2 d := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  have h := B2_two_mul d
  nlinarith [congrArg (fun x : ℤ => d * x) hk]

theorem even_coefficient_dvd_B2 (d : ℤ) {a : ℤ} (ha : 2 ∣ a) : d ∣ a * B2 d := by
  obtain ⟨k, rfl⟩ := ha
  refine ⟨k * (d - 1), ?_⟩
  have h := B2_two_mul d
  nlinarith [congrArg (fun x : ℤ => k * x) h]

theorem smaller_order_dvd_B2_larger (d q : ℤ) (hq : 2 ∣ q) : d ∣ B2 (d * q) := by
  obtain ⟨k, rfl⟩ := hq
  refine ⟨k * (d * (2 * k) - 1), ?_⟩
  have h := B2_two_mul (d * (2 * k))
  nlinarith

end GammaFour
