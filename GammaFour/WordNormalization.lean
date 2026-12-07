import GammaFour.CommPower
import GammaFour.Arithmetic

namespace GammaFour

variable {G : Type*} [Group G]

theorem word_factor_normalized (h4 : gamma G 4 = ⊥)
    (C : TaharaData G) (P : TaharaParameters C.s C.t) (hP : Satisfies C P)
    (p : Tahara.StrictPair C.s) :
    paperComm (C.x p.i ^ (P.u p * (C.d p.j : ℤ))) (C.x p.j) =
      paperComm (C.x p.i) (C.x p.j) ^ (P.u p * (C.d p.j : ℤ)) := by
  rw [comm_zpow_left_classThree h4]
  have hperiod : triple (C.x p.i) (C.x p.j) (C.x p.i) ^ (C.d p.i : ℤ) = 1 := by
    exact_mod_cast triple_period_first h4 (C.x p.i) (C.x p.j) (C.x p.i)
      (C.d p.i) (C.x_power_mem p.i)
  rw [zpow_eq_one_of_period_dvd hperiod (T3_dvd_correction C P hP p), mul_one]

/-- Formula (4.6); every exponent is an integer. -/
theorem word_normalized (h4 : gamma G 4 = ⊥)
    (C : TaharaData G) (P : TaharaParameters C.s C.t) (hP : Satisfies C P) :
    word C P = Tahara.orderedProduct (fun p : Tahara.StrictPair C.s =>
      paperComm (C.x p.i) (C.x p.j) ^ (P.u p * (C.d p.j : ℤ))) := by
  rw [word_eq_first_block h4]
  congr 1
  funext p
  exact word_factor_normalized h4 C P hP p

end GammaFour
