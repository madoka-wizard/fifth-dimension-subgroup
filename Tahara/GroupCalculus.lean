import Tahara.Specification
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Elementary group calculus

These lemmas fix the commutator convention once and prove the universal
identities used later.  The class-four centrality statement is derived from
the actual lower central series; it is not included in the coordinate data.
-/

namespace Tahara

variable {G : Type*} [Group G]

theorem commR_eq_mathlib (a b : G) :
    commR a b = ⁅a⁻¹, b⁻¹⁆ := by
  simp [commR, commutatorElement_def]

@[simp]
theorem commR_one_left (b : G) : commR 1 b = 1 := by
  simp [commR]

@[simp]
theorem commR_one_right (a : G) : commR a 1 = 1 := by
  simp [commR]

@[simp]
theorem commR_self (a : G) : commR a a = 1 := by
  simp [commR]

theorem commR_eq_one_iff_commute {a b : G} : commR a b = 1 ↔ Commute a b := by
  rw [commR_eq_mathlib, commutatorElement_eq_one_iff_commute, Commute.inv_inv_iff]

/-- Paper conjugation notation `a^b = b⁻¹ab`. -/
def conjR (a b : G) : G := b⁻¹ * a * b

theorem commR_mul_left (a b c : G) :
    commR (a * b) c = conjR (commR a c) b * commR b c := by
  simp only [commR, conjR, mul_inv_rev]
  group

theorem commR_mul_right (a b c : G) :
    commR a (b * c) = commR a c * conjR (commR a b) c := by
  simp only [commR, conjR, mul_inv_rev]
  group

theorem commR_mem_commutator {H K : Subgroup G} {a b : G}
    (ha : a ∈ H) (hb : b ∈ K) : commR a b ∈ ⁅H, K⁆ := by
  rw [commR_eq_mathlib]
  exact Subgroup.commutator_mem_commutator (H.inv_mem ha) (K.inv_mem hb)

@[simp]
theorem gamma_one : gamma G 1 = ⊤ := by
  simp [gamma]

theorem gamma_succ_succ (n : ℕ) :
    gamma G (n + 2) = ⁅gamma G (n + 1), (⊤ : Subgroup G)⁆ := by
  simp only [gamma]
  congr

theorem gamma_antitone : Antitone (gamma G) := by
  intro a b hab
  exact lowerCentralSeries_antitone (Nat.sub_le_sub_right hab 1)

theorem gamma_normal (n : ℕ) : (gamma G n).Normal := by
  exact lowerCentralSeries_normal (n - 1)

theorem gamma_succ_of_pos (n : ℕ) (hn : 1 ≤ n) :
    gamma G (n + 1) = ⁅gamma G n, (⊤ : Subgroup G)⁆ := by
  cases n with
  | zero => omega
  | succ k => simpa [Nat.add_assoc] using gamma_succ_succ (G := G) k

/-- The Three Subgroups Lemma in containment form. -/
theorem commutator_commutator_le_of_rotate
    {H₁ H₂ H₃ N : Subgroup G} [N.Normal]
    (h₁ : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h₂ : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) :
    ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  let f : G →* G ⧸ N := QuotientGroup.mk' N
  have h₁map : (⁅⁅H₂, H₃⁆, H₁⁆ : Subgroup G).map f = ⊥ := by
    rw [Subgroup.map_eq_bot_iff]
    simpa [f, QuotientGroup.ker_mk'] using h₁
  have h₂map : (⁅⁅H₃, H₁⁆, H₂⁆ : Subgroup G).map f = ⊥ := by
    rw [Subgroup.map_eq_bot_iff]
    simpa [f, QuotientGroup.ker_mk'] using h₂
  rw [Subgroup.map_commutator, Subgroup.map_commutator] at h₁map h₂map
  have hrot := Subgroup.commutator_commutator_eq_bot_of_rotate h₁map h₂map
  have hmap : (⁅⁅H₁, H₂⁆, H₃⁆ : Subgroup G).map f = ⊥ := by
    simpa only [Subgroup.map_commutator] using hrot
  rw [Subgroup.map_eq_bot_iff] at hmap
  simpa [f, QuotientGroup.ker_mk'] using hmap

/-- Weighted lower-central commutator inclusion (6.2). -/
theorem gamma_commutator_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⁅gamma G a, gamma G b⁆ ≤ gamma G (a + b) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
      cases b with
      | zero => omega
      | succ b =>
          by_cases hb0 : b = 0
          · subst b
            simpa [gamma_one] using le_of_eq (gamma_succ_of_pos (G := G) a ha).symm
          · have hbpos : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
            let N : Subgroup G := gamma G (a + (b + 1))
            letI : N.Normal := gamma_normal (G := G) (a + (b + 1))
            have h₁ : ⁅⁅(⊤ : Subgroup G), gamma G a⁆, gamma G b⁆ ≤ N := by
              have hi := ih b (Nat.lt_succ_self b) (a + 1) (by omega) hbpos
              have htopa : ⁅(⊤ : Subgroup G), gamma G a⁆ = gamma G (a + 1) :=
                (Subgroup.commutator_comm _ _).trans
                  (gamma_succ_of_pos (G := G) a ha).symm
              rw [htopa]
              simpa [N, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi
            have h₂ : ⁅⁅gamma G a, gamma G b⁆, (⊤ : Subgroup G)⁆ ≤ N := by
              have hi := ih b (Nat.lt_succ_self b) a ha hbpos
              calc
                ⁅⁅gamma G a, gamma G b⁆, (⊤ : Subgroup G)⁆
                    ≤ ⁅gamma G (a + b), (⊤ : Subgroup G)⁆ :=
                      Subgroup.commutator_mono hi le_rfl
                _ = gamma G (a + b + 1) :=
                      (gamma_succ_of_pos (G := G) (a + b) (by omega)).symm
                _ = N := by simp [N, Nat.add_assoc]
            have hthree : ⁅⁅gamma G b, (⊤ : Subgroup G)⁆, gamma G a⁆ ≤ N :=
              commutator_commutator_le_of_rotate h₁ h₂
            rw [← gamma_succ_of_pos (G := G) b hbpos] at hthree
            exact (Subgroup.commutator_comm_le (gamma G a) (gamma G (b + 1))).trans hthree

theorem gamma_five_eq_commutator_gamma_four :
    gamma G 5 = ⁅gamma G 4, (⊤ : Subgroup G)⁆ := by
  simpa using gamma_succ_succ (G := G) 3

theorem gamma4_commutes (hclass : gamma G 5 = ⊥) {a : G}
    (ha : a ∈ gamma G 4) (b : G) : Commute a b := by
  apply commR_eq_one_iff_commute.mp
  have hm : commR a b ∈ ⁅gamma G 4, (⊤ : Subgroup G)⁆ :=
    commR_mem_commutator ha (Subgroup.mem_top b)
  rw [← gamma_five_eq_commutator_gamma_four, hclass] at hm
  exact Subgroup.mem_bot.mp hm

theorem gamma4_le_center (hclass : gamma G 5 = ⊥) :
    gamma G 4 ≤ Subgroup.center G := by
  intro a ha
  rw [Subgroup.mem_center_iff]
  exact fun b => (gamma4_commutes hclass ha b).eq.symm

theorem gamma2_gamma3_commutator_eq_bot (hclass : gamma G 5 = ⊥) :
    ⁅gamma G 2, gamma G 3⁆ = ⊥ := by
  apply le_bot_iff.mp
  simpa [hclass] using gamma_commutator_le (G := G) 2 3 (by omega) (by omega)

theorem gamma2_gamma3_commute (hclass : gamma G 5 = ⊥)
    {a b : G} (ha : a ∈ gamma G 2) (hb : b ∈ gamma G 3) : Commute a b := by
  apply commR_eq_one_iff_commute.mp
  have hm := commR_mem_commutator ha hb
  rw [gamma2_gamma3_commutator_eq_bot hclass] at hm
  exact Subgroup.mem_bot.mp hm

theorem gamma3_commutator_eq_bot (hclass : gamma G 5 = ⊥) :
    ⁅gamma G 3, gamma G 3⁆ = ⊥ := by
  apply le_bot_iff.mp
  have h36 := gamma_commutator_le (G := G) 3 3 (by omega) (by omega)
  exact h36.trans ((gamma_antitone (G := G) (by omega : 5 ≤ 6)).trans (le_of_eq hclass))

theorem gamma3_mul_comm (hclass : gamma G 5 = ⊥) (a b : gamma G 3) :
    a * b = b * a := by
  have hm : ⁅(a : G), (b : G)⁆ ∈ ⁅gamma G 3, gamma G 3⁆ :=
    Subgroup.commutator_mem_commutator a.2 b.2
  rw [gamma3_commutator_eq_bot hclass] at hm
  have heq : ⁅(a : G), (b : G)⁆ = (1 : G) := Subgroup.mem_bot.mp hm
  apply Subtype.ext
  exact commutatorElement_eq_one_iff_mul_comm.mp heq

def gamma3CommGroup (hclass : gamma G 5 = ⊥) : CommGroup (gamma G 3) :=
  { inferInstanceAs (Group (gamma G 3)) with
    mul_comm := gamma3_mul_comm hclass }

theorem gamma4_mul_comm (hclass : gamma G 5 = ⊥) (a b : gamma G 4) :
    a * b = b * a := by
  apply Subtype.ext
  exact (gamma4_commutes hclass a.2 (b : G)).eq

/-- The fourth lower-central layer is an abelian group in class at most four.
This instance is kept explicit so that using it cannot accidentally hide the
nilpotency hypothesis. -/
def gamma4CommGroup (hclass : gamma G 5 = ⊥) : CommGroup (gamma G 4) :=
  { inferInstanceAs (Group (gamma G 4)) with
    mul_comm := gamma4_mul_comm hclass }

theorem commR_pow_left_nat_of_commute {a x : G}
    (h : Commute a (commR a x)) (n : ℕ) :
    commR (a ^ n) x = commR a x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, commR_mul_left, ih, pow_succ]
      have hconj : conjR (commR a x ^ n) a = commR a x ^ n := by
        exact (h.pow_right n).inv_mul_cancel
      rw [hconj]

theorem commR_inv_left_of_commute {a x : G} (h : Commute a (commR a x)) :
    commR a⁻¹ x = (commR a x)⁻¹ := by
  have hconj : conjR (commR a x) a⁻¹ = commR a x := by
    unfold conjR
    rw [inv_inv, h.eq, mul_inv_cancel_right]
  have hm := commR_mul_left a a⁻¹ x
  rw [mul_inv_cancel, commR_one_left, hconj] at hm
  exact (mul_eq_one_iff_inv_eq.mp hm.symm).symm

theorem commR_zpow_left_of_commute {a x : G}
    (h : Commute a (commR a x)) (n : ℤ) :
    commR (a ^ n) x = commR a x ^ n := by
  cases n with
  | ofNat n => simpa using commR_pow_left_nat_of_commute h n
  | negSucc n =>
      have hinvcomm : Commute a⁻¹ (commR a⁻¹ x) := by
        rw [commR_inv_left_of_commute h]
        exact h.inv_inv
      have hi := commR_pow_left_nat_of_commute (a := a⁻¹) (x := x) hinvcomm (n + 1)
      rw [commR_inv_left_of_commute h] at hi
      simpa [zpow_negSucc] using hi

theorem commR_zpow_left_of_mem_gamma2 (hclass : gamma G 5 = ⊥)
    {a x : G} (ha : a ∈ gamma G 2) (n : ℤ) :
    commR (a ^ n) x = commR a x ^ n := by
  have hq : commR a x ∈ gamma G 3 := by
    have hm := commR_mem_commutator ha (Subgroup.mem_top x)
    rw [← gamma_succ_of_pos (G := G) 2 (by omega)] at hm
    exact hm
  exact commR_zpow_left_of_commute (gamma2_gamma3_commute hclass ha hq) n

end Tahara
