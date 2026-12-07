import GammaFour.EvenLift
import GammaFour.CoordinateOrders
import GammaFour.TaharaMatrixLift
import GammaFour.Arithmetic

namespace GammaFour

theorem evenOrderRatios_of_two_powers {s : ℕ} (d : Fin s → ℤ)
    (hd : ∀ i, ∃ k : ℕ, d i = (2 : ℤ) ^ k) : EvenOrderRatios d := by
  intro i j hij
  obtain ⟨a, ha⟩ := hd i
  obtain ⟨b, hb⟩ := hd j
  have hab : a ≠ b := by intro h; exact hij (ha.trans (h ▸ hb.symm))
  rcases lt_or_gt_of_ne hab with h | h
  · right
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.le
    refine ⟨(2 : ℤ) ^ k, ?_, dvd_pow_self _ (by omega : k ≠ 0)⟩
    rw [ha, hb, hk, pow_add]
  · left
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.le
    refine ⟨(2 : ℤ) ^ k, ?_, dvd_pow_self _ (by omega : k ≠ 0)⟩
    rw [ha, hb, hk, pow_add]

variable {G : Type*} [Group G]

theorem coordinate_two_power_ratios (hG : IsPGroup 2 G) (C : TaharaData G) :
    EvenOrderRatios (fun i => (C.d i : ℤ)) := by
  apply evenOrderRatios_of_two_powers
  intro i
  obtain ⟨k, hk⟩ := coordinate_d_prime_power (by decide : Nat.Prime 2) hG C i
  exact ⟨k, by exact_mod_cast hk⟩

theorem coordinate_d_even (hG : IsPGroup 2 G) (C : TaharaData G) (i : Fin C.s) :
    2 ∣ (C.d i : ℤ) := by
  obtain ⟨k, hk⟩ := coordinate_d_prime_power (by decide : Nat.Prime 2) hG C i
  have hn : k ≠ 0 := by intro h; have := C.d_ge_two i; simp [h] at hk; omega
  have hh : (C.d i : ℤ) = (2 : ℤ) ^ k := by exact_mod_cast hk
  rw [hh]
  exact dvd_pow_self _ hn

/-- The integral lift with the additional evenness required in characteristic two. -/
theorem tahara_evenLiftWitness_exists (hG : IsPGroup 2 G) (C : TaharaData G)
    (P : TaharaParameters C.s C.t) (hP : Satisfies C P) :
    ∃ W : LiftWitness (fun i => (C.d i : ℤ)) (fun k => (C.e k : ℤ)) C.b
      (pairMatrix C P), W.EvenBlocks := by
  obtain ⟨W⟩ := liftWitness_exists C P hP
  apply evenLiftWitness_exists (fun i => by have := C.d_ge_two i; omega)
    (coordinate_two_power_ratios hG C) _ _ W
  · intro i j
    exact dvd_mul_left _ _
  · intro i j hij
    have upper (i j : Fin C.s) (hij : (C.d i : ℤ) = C.d j) (hlt : i < j) :
        2 * (C.d i : ℤ) ∣ pairMatrix C P i j := by
      have heq : C.d i = C.d j := by exact_mod_cast hij
      obtain ⟨k, hk⟩ := T3_even_u_equal_even_order C P hP
        (Tahara.StrictPair.mk i j hlt) heq (coordinate_d_even hG C i)
      refine ⟨k, ?_⟩
      rw [pairMatrix_upper C P i j hlt, hk, ← hij]
      ring
    rcases lt_trichotomy i j with h | rfl | h
    · exact upper i j hij h
    · simp [pairMatrix, parameterU]
    · have hh := upper j i hij.symm h
      have hs := congrFun (congrFun (pairMatrix_skew C P) i) j
      change pairMatrix C P j i = -pairMatrix C P i j at hs
      rw [← hij, hs] at hh
      exact dvd_neg.mp hh

end GammaFour
