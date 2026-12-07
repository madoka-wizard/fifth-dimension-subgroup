import GammaFour.Binomial
import GammaFour.TaharaBridge

namespace GammaFour

variable {G : Type*} [Group G]

theorem T3_dvd_correction (C : TaharaData G) (P : TaharaParameters C.s C.t)
    (hP : Satisfies C P) (p : Tahara.StrictPair C.s) :
    (C.d p.i : ℤ) ∣ B2 (P.u p * (C.d p.j : ℤ)) := by
  have hd : (C.d p.i : ℤ) * (C.dRatio p.i p.j : ℤ) = C.d p.j := by
    exact_mod_cast C.d_mul_dRatio p.2.le
  have ht := hP.t3 p.i p.j p.2
  have he : Tahara.StrictPair.mk p.i p.j p.2 = p := rfl
  rw [he] at ht
  change P.u p * (C.dRatio p.i p.j : ℤ) * (Nat.choose (C.d p.i) 2 : ℤ) +
    (C.d p.i : ℤ) * P.w (Tahara.WeakTriple.iij p.i p.j p.2) +
    (C.d p.j : ℤ) * P.w'' (Tahara.DoublePrimeTriple.iij p.i p.j p.2) = 0 at ht
  rw [← B2_natCast] at ht
  have hbase : (C.d p.i : ℤ) ∣ (P.u p * (C.dRatio p.i p.j : ℤ)) * B2 (C.d p.i) := by
    refine ⟨-P.w (Tahara.WeakTriple.iij p.i p.j p.2) -
      (C.dRatio p.i p.j : ℤ) * P.w'' (Tahara.DoublePrimeTriple.iij p.i p.j p.2), ?_⟩
    rw [← hd] at ht
    linear_combination ht
  have hexp : P.u p * (C.d p.j : ℤ) =
      (P.u p * (C.dRatio p.i p.j : ℤ)) * (C.d p.i : ℤ) := by
    rw [← hd]; ring
  rw [hexp, B2_mul]
  apply dvd_add hbase
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _

theorem T3_even_u_equal_even_order (C : TaharaData G) (P : TaharaParameters C.s C.t)
    (hP : Satisfies C P) (p : Tahara.StrictPair C.s)
    (heq : C.d p.i = C.d p.j) (heven : 2 ∣ (C.d p.i : ℤ)) : 2 ∣ P.u p := by
  have hd : (C.d p.i : ℤ) ≠ 0 := by exact_mod_cast (by have := C.d_ge_two p.i; omega : C.d p.i ≠ 0)
  have hratio : C.dRatio p.i p.j = 1 := by
    unfold Tahara.CyclicCoordinates.dRatio
    rw [← heq]
    exact Nat.div_self (by have := C.d_ge_two p.i; omega)
  have ht := hP.t3 p.i p.j p.2
  change P.u p * (C.dRatio p.i p.j : ℤ) * (Nat.choose (C.d p.i) 2 : ℤ) +
    (C.d p.i : ℤ) * P.w (Tahara.WeakTriple.iij p.i p.j p.2) +
    (C.d p.j : ℤ) * P.w'' (Tahara.DoublePrimeTriple.iij p.i p.j p.2) = 0 at ht
  rw [hratio, Nat.cast_one, mul_one, ← heq, ← B2_natCast] at ht
  have hbin := B2_two_mul (C.d p.i)
  have hcancel : P.u p * ((C.d p.i : ℤ) - 1) +
      2 * (P.w (Tahara.WeakTriple.iij p.i p.j p.2) +
        P.w'' (Tahara.DoublePrimeTriple.iij p.i p.j p.2)) = 0 := by
    apply (mul_eq_zero.mp (show (C.d p.i : ℤ) * _ = 0 by
      linear_combination 2 * ht - P.u p * hbin)).resolve_left hd
  obtain ⟨k, hk⟩ := heven
  refine ⟨P.u p * k + P.w (Tahara.WeakTriple.iij p.i p.j p.2) +
    P.w'' (Tahara.DoublePrimeTriple.iij p.i p.j p.2), ?_⟩
  rw [hk] at hcancel
  linear_combination -hcancel

theorem unequal_orders_forward_coefficient_even {di dj q a a' u : ℤ}
    (hdi : di ≠ 0) (hq : dj = di * q) (heven : 2 ∣ q)
    (hpair : di * a - dj * a' = dj * u) : 2 ∣ a := by
  have ha : a = q * (u + a') := by
    apply mul_left_cancel₀ hdi
    rw [hq] at hpair
    linear_combination hpair
  rw [ha]
  exact dvd_mul_of_dvd_left heven _

end GammaFour
