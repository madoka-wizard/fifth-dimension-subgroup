import GammaFour.ClassThree
import GammaFour.Binomial

namespace GammaFour

variable {G : Type*} [Group G]

def conjugateHom (x : G) : G →* G where
  toFun a := conjugateBy a x
  map_one' := by simp [conjugateBy, Tahara.conjR]
  map_mul' a b := by simp [conjugateBy, Tahara.conjR, mul_assoc]

theorem conjugateHom_injective (x : G) : Function.Injective (conjugateHom x) := by
  intro a b hab
  change x⁻¹ * a * x = x⁻¹ * b * x at hab
  exact mul_left_cancel (mul_right_cancel hab)

/-- Formula (3.4) for all integer exponents, with no positivity assumption. -/
theorem comm_zpow_left_classThree (h4 : gamma G 4 = ⊥) (x y : G) (n : ℤ) :
    paperComm (x ^ n) y = paperComm x y ^ n * triple x y x ^ B2 n := by
  let c := paperComm x y
  let t := triple x y x
  let F (n : ℤ) := c ^ n * t ^ B2 n
  have htc : Commute t c := gamma3_commutes h4 (triple_mem_gamma3 x y x) c
  have htx : Commute t x := gamma3_commutes h4 (triple_mem_gamma3 x y x) x
  have hc : conjugateHom x c = c * t := conjugateBy_eq_mul_comm c x
  have ht : conjugateHom x t = t := htx.symm.inv_mul_cancel
  have hF (k : ℤ) : conjugateHom x (F k) * c = F (k + 1) := by
    dsimp only [F]
    rw [map_mul, map_zpow, map_zpow, hc, ht, htc.symm.mul_zpow,
      B2_succ, zpow_add, zpow_add, zpow_one]
    calc
      c ^ k * t ^ k * t ^ B2 k * c = c ^ k * (t ^ k * t ^ B2 k) * c := by group
      _ = c ^ k * c * (t ^ k * t ^ B2 k) := by
        rw [mul_assoc, ((htc.zpow_left k).mul_left (htc.zpow_left (B2 k))).eq]
        group
      _ = c ^ k * c * (t ^ B2 k * t ^ k) := by rw [(Commute.zpow_zpow_self t k (B2 k)).eq]
  have step (k : ℤ) :
      paperComm (x ^ k) y = F k ↔ paperComm (x ^ (k + 1)) y = F (k + 1) := by
    rw [zpow_add, zpow_one]
    change _ ↔ Tahara.commR (x ^ k * x) y = _
    rw [Tahara.commR_mul_left, ← hF]
    change _ ↔ conjugateHom x (paperComm (x ^ k) y) * c = conjugateHom x (F k) * c
    rw [mul_right_cancel_iff, (conjugateHom_injective x).eq_iff]
  change paperComm (x ^ n) y = F n
  induction n using Int.induction_on with
  | zero => simp [F, c, t, paperComm]
  | succ k ih => exact (step k).mp ih
  | pred k ih =>
    exact (step (-(k : ℤ) - 1)).mpr (by simpa using ih)

end GammaFour
