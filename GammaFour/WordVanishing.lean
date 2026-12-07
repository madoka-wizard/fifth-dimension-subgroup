import GammaFour.WordCollection
import GammaFour.PrimaryArithmetic

namespace GammaFour

variable {G : Type*} [Group G]

theorem triple_corrections_vanish_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hG : IsPGroup p G) (h4 : gamma G 4 = ⊥) (C : TaharaData G)
    (a : Fin C.s → Fin C.s → ℤ) (i j : Fin C.s) :
    triple (C.x i) (C.x j) (C.x i) ^ (a i j * B2 (C.d i)) = 1 := by
  have hperiod : triple (C.x i) (C.x j) (C.x i) ^ (C.d i : ℤ) = 1 := by
    exact_mod_cast triple_period_first h4 _ _ _ _ (C.x_power_mem i)
  apply zpow_eq_one_of_period_dvd hperiod
  apply dvd_mul_of_dvd_right
  apply odd_order_dvd_B2
  obtain ⟨k, hk⟩ := coordinate_d_prime_power hp hG C i
  have hodd : Odd (C.d i) := hk ▸ (hp.odd_of_ne_two hp2).pow
  exact_mod_cast hodd

theorem triple_corrections_vanish_two (hG : IsPGroup 2 G) (h4 : gamma G 4 = ⊥)
    (C : TaharaData G) (P : TaharaParameters C.s C.t)
    (W : LiftWitness (fun i => (C.d i : ℤ)) (fun k => (C.e k : ℤ)) C.b
      (pairMatrix C P)) (hW : W.EvenBlocks) (i j : Fin C.s) :
    triple (C.x i) (C.x j) (C.x i) ^ (W.a i j * B2 (C.d i)) = 1 := by
  have first : triple (C.x i) (C.x j) (C.x i) ^ (C.d i : ℤ) = 1 := by
    exact_mod_cast triple_period_first h4 _ _ _ _ (C.x_power_mem i)
  have second : triple (C.x i) (C.x j) (C.x i) ^ (C.d j : ℤ) = 1 := by
    exact_mod_cast triple_period_second h4 _ _ _ _ (C.x_power_mem j)
  by_cases hij : (C.d i : ℤ) = C.d j
  · exact zpow_eq_one_of_period_dvd first (even_coefficient_dvd_B2 _ (hW i j hij))
  · rcases coordinate_two_power_ratios hG C i j hij with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
    · apply zpow_eq_one_of_period_dvd second
      apply dvd_mul_of_dvd_right
      change (C.d i : ℤ) = (C.d j : ℤ) * q at hq
      rw [hq]
      exact smaller_order_dvd_B2_larger _ _ he
    · apply zpow_eq_one_of_period_dvd first
      apply even_coefficient_dvd_B2
      apply unequal_orders_forward_coefficient_even
        (di := (C.d i : ℤ)) (dj := (C.d j : ℤ)) (q := q)
        (a' := W.a j i) (u := parameterU C P i j)
        (by have := C.d_ge_two i; omega) hq he
      simpa only [pairMatrix, mul_comm] using W.pair i j

/-- Every admissible Tahara word vanishes in a primary group of class at most three. -/
theorem admissible_word_eq_one {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (h4 : gamma G 4 = ⊥) (C : TaharaData G)
    (P : TaharaParameters C.s C.t) (hP : Satisfies C P) : word C P = 1 := by
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨W, hW⟩ := tahara_evenLiftWitness_exists hG C P hP
    exact word_eq_one_of_triple_corrections h4 C P hP W
      (triple_corrections_vanish_two hG h4 C P W hW)
  · obtain ⟨W⟩ := liftWitness_exists C P hP
    exact word_eq_one_of_triple_corrections h4 C P hP W
      (triple_corrections_vanish_odd hp hp2 hG h4 C W.a)

end GammaFour
