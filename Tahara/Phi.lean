import Tahara.Relations
import Tahara.I3Basis
import Tahara.AugmentationQuotient
import Mathlib.Data.Int.GCD

/-!
# The coordinate map to `I³ / I⁵`

We first prove the four integral annihilator statements that make the
finite cyclic coordinate blocks well-defined.  No presentation-completeness
argument is used here.
-/

namespace Tahara

variable {G : Type*} [Group G]

/-- If `B` has augmentation weight `w`, its nonlinear lower binomial tail
has weight at least `2w`. -/
theorem higherBinomial_mem_AugPow_twice {w : ℕ} {B : ZG G}
    (hw : 1 ≤ w) (hB : B ∈ AugPow G w) (m : ℕ) :
    higherBinomial B m ∈ AugPow G (2 * w) := by
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  have hpow := pow_mem_AugPow G hB (k + 2)
  apply AugPow_antitone_of_pos G (by omega : 1 ≤ 2 * w) _ hpow
  calc
    2 * w = w * 2 := Nat.mul_comm _ _
    _ ≤ w * (k + 2) := Nat.mul_le_mul_left w (by omega)

namespace CyclicCoordinates

variable (C : CyclicCoordinates G)

/-- G2: the first cyclic order annihilates every ordered quartic X
monomial modulo `I⁵`. -/
theorem d_smul_xxxx_mem_AugPow_five
    (i j k l : Fin C.s) :
    (C.d i : ℤ) •
        (delta G (C.x i) * delta G (C.x j) *
          delta G (C.x k) * delta G (C.x l)) ∈ AugPow G 5 := by
  let tail := delta G (C.x j) * (delta G (C.x k) * delta G (C.x l))
  have hj : delta G (C.x j) ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hk : delta G (C.x k) ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hl : delta G (C.x l) ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have htail : tail ∈ AugPow G 3 := by
    dsimp only [tail]
    exact mul_mem_AugPow_all G hj (mul_mem_AugPow_all G hk hl)
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.x i) (C.d_ge_two i)
  have hpowerDelta : delta G (C.x i ^ C.d i) ∈ AugPow G 2 :=
    delta_gamma_mem 2 (C.x_power_mem i)
  have hfirst : delta G (C.x i ^ C.d i) * tail ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpowerDelta htail
  have hpow : delta G (C.x i) ^ C.d i ∈ AugPow G (C.d i) := by
    simpa using pow_mem_AugPow G (delta_mem_AugPow_one G (C.x i)) (C.d i)
  have hpow2 : delta G (C.x i) ^ C.d i ∈ AugPow G 2 :=
    AugPow_antitone_of_pos G (by omega) (C.d_ge_two i) hpow
  have hsecond : delta G (C.x i) ^ C.d i * tail ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpow2 htail
  have hhigher : higherBinomial (delta G (C.x i)) (C.d i) ∈ AugPow G 2 :=
    higherBinomial_mem_AugPow_two (G := G) (g := C.x i) (C.d i)
  have hthird : higherBinomial (delta G (C.x i)) (C.d i) * tail ∈
      AugPow G 5 := mul_mem_AugPow_all G hhigher htail
  simp only [mul_assoc]
  change (C.d i : ℤ) • (delta G (C.x i) * tail) ∈ AugPow G 5
  rw [← smul_mul_assoc, hlinear, sub_mul, sub_mul]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hfirst hsecond) hthird

private theorem d_smul_xxy_mem_AugPow_five
    (i j : Fin C.s) (k : Fin C.t) :
    (C.d i : ℤ) •
        (delta G (C.x i) * delta G (C.x j) * delta G (C.y k)) ∈
      AugPow G 5 := by
  let tail := delta G (C.x j) * delta G (C.y k)
  have hj : delta G (C.x j) ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hk : delta G (C.y k) ∈ AugPow G 2 := delta_gamma_mem 2 (C.y_mem k)
  have htail : tail ∈ AugPow G 3 := mul_mem_AugPow_all G hj hk
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.x i) (C.d_ge_two i)
  have hpowerDelta : delta G (C.x i ^ C.d i) ∈ AugPow G 2 :=
    delta_gamma_mem 2 (C.x_power_mem i)
  have hfirst : delta G (C.x i ^ C.d i) * tail ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpowerDelta htail
  have hpow : delta G (C.x i) ^ C.d i ∈ AugPow G (C.d i) := by
    simpa using pow_mem_AugPow G (delta_mem_AugPow_one G (C.x i)) (C.d i)
  have hpow2 : delta G (C.x i) ^ C.d i ∈ AugPow G 2 :=
    AugPow_antitone_of_pos G (by omega) (C.d_ge_two i) hpow
  have hsecond : delta G (C.x i) ^ C.d i * tail ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpow2 htail
  have hhigher : higherBinomial (delta G (C.x i)) (C.d i) ∈ AugPow G 2 :=
    higherBinomial_mem_AugPow_two (G := G) (g := C.x i) (C.d i)
  have hthird : higherBinomial (delta G (C.x i)) (C.d i) * tail ∈
      AugPow G 5 := mul_mem_AugPow_all G hhigher htail
  simp only [mul_assoc]
  change (C.d i : ℤ) • (delta G (C.x i) * tail) ∈ AugPow G 5
  rw [← smul_mul_assoc, hlinear, sub_mul, sub_mul]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hfirst hsecond) hthird

private theorem e_smul_xxy_mem_AugPow_five
    (i j : Fin C.s) (k : Fin C.t) :
    (C.e k : ℤ) •
        (delta G (C.x i) * delta G (C.x j) * delta G (C.y k)) ∈
      AugPow G 5 := by
  let pre := delta G (C.x i) * delta G (C.x j)
  have hi : delta G (C.x i) ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hj : delta G (C.x j) ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hpre : pre ∈ AugPow G 2 := mul_mem_AugPow_all G hi hj
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.y k) (C.e_ge_two k)
  have hpowerDelta : delta G (C.y k ^ C.e k) ∈ AugPow G 3 :=
    delta_gamma_mem 3 (C.y_power_mem k)
  have hfirst : pre * delta G (C.y k ^ C.e k) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpre hpowerDelta
  have hy : delta G (C.y k) ∈ AugPow G 2 := delta_gamma_mem 2 (C.y_mem k)
  have hpow := pow_mem_AugPow G hy (C.e k)
  have hpow4 : delta G (C.y k) ^ C.e k ∈ AugPow G 4 :=
    AugPow_antitone_of_pos G (by omega) (by
      have := C.e_ge_two k
      omega) hpow
  have hsecond : pre * delta G (C.y k) ^ C.e k ∈ AugPow G 6 :=
    mul_mem_AugPow_all G hpre hpow4
  have hsecond5 : pre * delta G (C.y k) ^ C.e k ∈ AugPow G 5 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hsecond
  have hhigher : higherBinomial (delta G (C.y k)) (C.e k) ∈ AugPow G 4 :=
    higherBinomial_mem_AugPow_twice (G := G) (by omega) hy (C.e k)
  have hthird6 : pre * higherBinomial (delta G (C.y k)) (C.e k) ∈
      AugPow G 6 := mul_mem_AugPow_all G hpre hhigher
  have hthird : pre * higherBinomial (delta G (C.y k)) (C.e k) ∈
      AugPow G 5 := AugPow_antitone_of_pos G (by omega) (by omega) hthird6
  change (C.e k : ℤ) • (pre * delta G (C.y k)) ∈ AugPow G 5
  rw [← mul_smul_comm, hlinear, mul_sub, mul_sub]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hfirst hsecond5) hthird

/-- G3: the gcd order annihilates the mixed `XXY` coordinate. -/
theorem gcd_de_smul_xxy_mem_AugPow_five
    (i j : Fin C.s) (k : Fin C.t) :
    (Nat.gcd (C.d i) (C.e k) : ℤ) •
        (delta G (C.x i) * delta G (C.x j) * delta G (C.y k)) ∈
      AugPow G 5 := by
  let z := delta G (C.x i) * delta G (C.x j) * delta G (C.y k)
  have hd : (C.d i : ℤ) • z ∈ AugPow G 5 :=
    d_smul_xxy_mem_AugPow_five C i j k
  have he : (C.e k : ℤ) • z ∈ AugPow G 5 :=
    e_smul_xxy_mem_AugPow_five C i j k
  have hA : ((C.d i : ℤ) * Nat.gcdA (C.d i) (C.e k)) • z ∈
      AugPow G 5 := by
    rw [mul_comm (C.d i : ℤ), mul_smul]
    exact Submodule.smul_mem _ _ hd
  have hB : ((C.e k : ℤ) * Nat.gcdB (C.d i) (C.e k)) • z ∈
      AugPow G 5 := by
    rw [mul_comm (C.e k : ℤ), mul_smul]
    exact Submodule.smul_mem _ _ he
  rw [Nat.gcd_eq_gcd_ab, add_smul]
  exact Submodule.add_mem _ hA hB

private theorem d_smul_xz_mem_AugPow_five
    (i : Fin C.s) (l : Fin C.r) :
    (C.d i : ℤ) • (delta G (C.x i) * delta G (C.z l)) ∈ AugPow G 5 := by
  have hz : delta G (C.z l) ∈ AugPow G 3 := delta_gamma_mem 3 (C.z_mem l)
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.x i) (C.d_ge_two i)
  have hpowerDelta : delta G (C.x i ^ C.d i) ∈ AugPow G 2 :=
    delta_gamma_mem 2 (C.x_power_mem i)
  have hfirst : delta G (C.x i ^ C.d i) * delta G (C.z l) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpowerDelta hz
  have hpow : delta G (C.x i) ^ C.d i ∈ AugPow G (C.d i) := by
    simpa using pow_mem_AugPow G (delta_mem_AugPow_one G (C.x i)) (C.d i)
  have hpow2 : delta G (C.x i) ^ C.d i ∈ AugPow G 2 :=
    AugPow_antitone_of_pos G (by omega) (C.d_ge_two i) hpow
  have hsecond : delta G (C.x i) ^ C.d i * delta G (C.z l) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpow2 hz
  have hhigher : higherBinomial (delta G (C.x i)) (C.d i) ∈ AugPow G 2 :=
    higherBinomial_mem_AugPow_two (G := G) (g := C.x i) (C.d i)
  have hthird : higherBinomial (delta G (C.x i)) (C.d i) * delta G (C.z l) ∈
      AugPow G 5 := mul_mem_AugPow_all G hhigher hz
  rw [← smul_mul_assoc, hlinear, sub_mul, sub_mul]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hfirst hsecond) hthird

private theorem f_smul_xz_mem_AugPow_five
    (i : Fin C.s) (l : Fin C.r) :
    (C.f l : ℤ) • (delta G (C.x i) * delta G (C.z l)) ∈ AugPow G 5 := by
  have hx : delta G (C.x i) ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hz : delta G (C.z l) ∈ AugPow G 3 := delta_gamma_mem 3 (C.z_mem l)
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.z l) (C.f_ge_two l)
  have hpowerDelta : delta G (C.z l ^ C.f l) ∈ AugPow G 4 :=
    delta_gamma_mem 4 (C.z_power_mem l)
  have hfirst : delta G (C.x i) * delta G (C.z l ^ C.f l) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hx hpowerDelta
  have hpow := pow_mem_AugPow G hz (C.f l)
  have hpow6 : delta G (C.z l) ^ C.f l ∈ AugPow G 6 :=
    AugPow_antitone_of_pos G (by omega) (by
      have := C.f_ge_two l
      omega) hpow
  have hsecond7 : delta G (C.x i) * delta G (C.z l) ^ C.f l ∈ AugPow G 7 :=
    mul_mem_AugPow_all G hx hpow6
  have hsecond : delta G (C.x i) * delta G (C.z l) ^ C.f l ∈ AugPow G 5 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hsecond7
  have hhigher : higherBinomial (delta G (C.z l)) (C.f l) ∈ AugPow G 6 :=
    higherBinomial_mem_AugPow_twice (G := G) (by omega) hz (C.f l)
  have hthird7 : delta G (C.x i) * higherBinomial (delta G (C.z l)) (C.f l) ∈
      AugPow G 7 := mul_mem_AugPow_all G hx hhigher
  have hthird : delta G (C.x i) * higherBinomial (delta G (C.z l)) (C.f l) ∈
      AugPow G 5 := AugPow_antitone_of_pos G (by omega) (by omega) hthird7
  rw [← mul_smul_comm, hlinear, mul_sub, mul_sub]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hfirst hsecond) hthird

/-- G4: the gcd order annihilates the mixed `XZ` coordinate. -/
theorem gcd_df_smul_xz_mem_AugPow_five
    (i : Fin C.s) (l : Fin C.r) :
    (Nat.gcd (C.d i) (C.f l) : ℤ) •
        (delta G (C.x i) * delta G (C.z l)) ∈ AugPow G 5 := by
  let z := delta G (C.x i) * delta G (C.z l)
  have hd : (C.d i : ℤ) • z ∈ AugPow G 5 := d_smul_xz_mem_AugPow_five C i l
  have hf : (C.f l : ℤ) • z ∈ AugPow G 5 := f_smul_xz_mem_AugPow_five C i l
  have hA : ((C.d i : ℤ) * Nat.gcdA (C.d i) (C.f l)) • z ∈
      AugPow G 5 := by
    rw [mul_comm (C.d i : ℤ), mul_smul]
    exact Submodule.smul_mem _ _ hd
  have hB : ((C.f l : ℤ) * Nat.gcdB (C.d i) (C.f l)) • z ∈
      AugPow G 5 := by
    rw [mul_comm (C.f l : ℤ), mul_smul]
    exact Submodule.smul_mem _ _ hf
  rw [Nat.gcd_eq_gcd_ab, add_smul]
  exact Submodule.add_mem _ hA hB

/-- G5: `e_k` annihilates every ordered `Y_kY_l` coordinate. -/
theorem e_smul_yy_mem_AugPow_five (k l : Fin C.t) :
    (C.e k : ℤ) • (delta G (C.y k) * delta G (C.y l)) ∈ AugPow G 5 := by
  have hl : delta G (C.y l) ∈ AugPow G 2 := delta_gamma_mem 2 (C.y_mem l)
  have hk : delta G (C.y k) ∈ AugPow G 2 := delta_gamma_mem 2 (C.y_mem k)
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.y k) (C.e_ge_two k)
  have hpowerDelta : delta G (C.y k ^ C.e k) ∈ AugPow G 3 :=
    delta_gamma_mem 3 (C.y_power_mem k)
  have hfirst : delta G (C.y k ^ C.e k) * delta G (C.y l) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpowerDelta hl
  have hpow := pow_mem_AugPow G hk (C.e k)
  have hpow4 : delta G (C.y k) ^ C.e k ∈ AugPow G 4 :=
    AugPow_antitone_of_pos G (by omega) (by
      have := C.e_ge_two k
      omega) hpow
  have hsecond6 : delta G (C.y k) ^ C.e k * delta G (C.y l) ∈ AugPow G 6 :=
    mul_mem_AugPow_all G hpow4 hl
  have hsecond : delta G (C.y k) ^ C.e k * delta G (C.y l) ∈ AugPow G 5 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hsecond6
  have hhigher : higherBinomial (delta G (C.y k)) (C.e k) ∈ AugPow G 4 :=
    higherBinomial_mem_AugPow_twice (G := G) (by omega) hk (C.e k)
  have hthird6 : higherBinomial (delta G (C.y k)) (C.e k) * delta G (C.y l) ∈
      AugPow G 6 := mul_mem_AugPow_all G hhigher hl
  have hthird : higherBinomial (delta G (C.y k)) (C.e k) * delta G (C.y l) ∈
      AugPow G 5 := AugPow_antitone_of_pos G (by omega) (by omega) hthird6
  rw [← smul_mul_assoc, hlinear, sub_mul, sub_mul]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hfirst hsecond) hthird

end CyclicCoordinates

end Tahara
