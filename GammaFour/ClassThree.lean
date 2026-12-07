import GammaFour.CentralSeries

namespace GammaFour

variable {G : Type*} [Group G]

theorem comm_mem_gamma_two (a b : G) : paperComm a b ∈ gamma G 2 := by
  simpa [Tahara.gamma_succ_succ, Tahara.gamma_one] using
    Tahara.commR_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

theorem comm_gamma2_mem_gamma3 {a : G} (ha : a ∈ gamma G 2) (b : G) :
    paperComm a b ∈ gamma G 3 := by
  simpa only [Tahara.gamma_succ_succ] using
    Tahara.commR_mem_commutator ha (Subgroup.mem_top b)

theorem gamma3_central (h4 : gamma G 4 = ⊥) {a : G} (ha : a ∈ gamma G 3) (b : G) :
    paperComm a b = 1 := by
  have hm := Tahara.commR_mem_commutator ha (Subgroup.mem_top b)
  rw [← Tahara.gamma_succ_succ 2] at hm
  change paperComm a b ∈ gamma G 4 at hm
  rw [h4] at hm
  exact Subgroup.mem_bot.mp hm

theorem gamma3_commutes (h4 : gamma G 4 = ⊥) {a : G} (ha : a ∈ gamma G 3) (b : G) :
    Commute a b := Tahara.commR_eq_one_iff_commute.mp (gamma3_central h4 ha b)

theorem gamma2_commutative (h4 : gamma G 4 = ⊥) {a b : G}
    (ha : a ∈ gamma G 2) (hb : b ∈ gamma G 2) : Commute a b := by
  apply Tahara.commR_eq_one_iff_commute.mp
  have hm := Tahara.gamma_commutator_le (G := G) 2 2 (by decide) (by decide)
    (Tahara.commR_mem_commutator ha hb)
  change paperComm a b ∈ gamma G 4 at hm
  rw [h4] at hm
  exact Subgroup.mem_bot.mp hm

def gamma2CommGroup (h4 : gamma G 4 = ⊥) : CommGroup (gamma G 2) :=
  { inferInstanceAs (Group (gamma G 2)) with
    mul_comm := fun a b => Subtype.ext (gamma2_commutative h4 a.property b.property).eq }

abbrev triple (a b c : G) := paperComm (paperComm a b) c

theorem triple_mem_gamma3 (a b c : G) : triple a b c ∈ gamma G 3 :=
  comm_gamma2_mem_gamma3 (comm_mem_gamma_two a b) c

theorem triple_eq_one_of_first_mem_gamma2 (h4 : gamma G 4 = ⊥) {a : G}
    (ha : a ∈ gamma G 2) (b c : G) : triple a b c = 1 :=
  gamma3_central h4 (comm_gamma2_mem_gamma3 ha b) c

theorem triple_eq_one_of_second_mem_gamma2 (h4 : gamma G 4 = ⊥) (a : G) {b : G}
    (hb : b ∈ gamma G 2) (c : G) : triple a b c = 1 := by
  apply gamma3_central h4
  rw [paperComm_swap]
  exact (gamma G 3).inv_mem (comm_gamma2_mem_gamma3 hb a)

theorem triple_eq_one_of_third_mem_gamma2 (h4 : gamma G 4 = ⊥) (a b : G) {c : G}
    (hc : c ∈ gamma G 2) : triple a b c = 1 :=
  Tahara.commR_eq_one_iff_commute.mpr (gamma2_commutative h4 (comm_mem_gamma_two a b) hc)

theorem comm_gamma2_mul_left (h4 : gamma G 4 = ⊥) {a b : G}
    (ha : a ∈ gamma G 2) (_hb : b ∈ gamma G 2) (c : G) :
    paperComm (a * b) c = paperComm a c * paperComm b c := by
  change Tahara.commR (a * b) c = _
  rw [Tahara.commR_mul_left]
  rw [show Tahara.conjR (paperComm a c) b = paperComm a c from
    (gamma3_commutes h4 (comm_gamma2_mem_gamma3 ha c) b).symm.inv_mul_cancel]

theorem comm_gamma2_mul_right (h4 : gamma G 4 = ⊥) {a : G}
    (ha : a ∈ gamma G 2) (b c : G) :
    paperComm a (b * c) = paperComm a b * paperComm a c := by
  change Tahara.commR a (b * c) = _
  rw [Tahara.commR_mul_right]
  rw [show Tahara.conjR (paperComm a b) c = paperComm a b from
    (gamma3_commutes h4 (comm_gamma2_mem_gamma3 ha b) c).symm.inv_mul_cancel]
  exact (gamma3_commutes h4 (comm_gamma2_mem_gamma3 ha c) _).eq

def commFromGamma2Hom (h4 : gamma G 4 = ⊥) (a : gamma G 2) : G →* gamma G 3 where
  toFun b := ⟨paperComm a b, comm_gamma2_mem_gamma3 a.property b⟩
  map_one' := Subtype.ext (Tahara.commR_one_right (a : G))
  map_mul' b c := Subtype.ext (comm_gamma2_mul_right h4 a.property b c)

theorem comm_zpow_of_left_mem_gamma2 (h4 : gamma G 4 = ⊥) {a : G}
    (ha : a ∈ gamma G 2) (b : G) (n : ℤ) :
    paperComm (a ^ n) b = paperComm a b ^ n :=
  Tahara.commR_zpow_left_of_mem_gamma2 (classFour_of_classThree h4) ha n

theorem comm_zpow_of_right_mem_gamma2 (h4 : gamma G 4 = ⊥) (a : G) {b : G}
    (hb : b ∈ gamma G 2) (n : ℤ) :
    paperComm a (b ^ n) = paperComm a b ^ n := by
  rw [paperComm_swap, comm_zpow_of_left_mem_gamma2 h4 hb, paperComm_swap]
  simp

theorem comm_gamma2_zpow_right (h4 : gamma G 4 = ⊥) {a : G}
    (ha : a ∈ gamma G 2) (b : G) (n : ℤ) :
    paperComm a (b ^ n) = paperComm a b ^ n :=
  congrArg Subtype.val ((commFromGamma2Hom h4 ⟨a, ha⟩).map_zpow b n)

theorem zpow_eq_one_of_period_dvd {a : G} {d n : ℤ} (hd : a ^ d = 1) (hn : d ∣ n) :
    a ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [zpow_mul, hd, one_zpow]

theorem conjugateBy_eq_mul_comm (a b : G) : conjugateBy a b = a * paperComm a b := by
  simp [conjugateBy, paperComm, Tahara.conjR, Tahara.commR, mul_assoc]

theorem triple_mul_first (h4 : gamma G 4 = ⊥) (a a' b c : G) :
    triple (a * a') b c = triple a b c * triple a' b c := by
  have hab := comm_mem_gamma_two a b
  have hab' := comm_mem_gamma_two a' b
  have ht := triple_mem_gamma3 a b a'
  have ht2 := Tahara.gamma_antitone (G := G) (by decide : 2 ≤ 3) ht
  change paperComm (Tahara.commR (a * a') b) c = _
  rw [Tahara.commR_mul_left]
  change paperComm (conjugateBy (paperComm a b) a' * paperComm a' b) c = _
  rw [conjugateBy_eq_mul_comm, comm_gamma2_mul_left h4 ((gamma G 2).mul_mem hab ht2) hab',
    comm_gamma2_mul_left h4 hab ht2, gamma3_central h4 ht, mul_one]

theorem triple_swap (h4 : gamma G 4 = ⊥) (a b c : G) :
    triple b a c = (triple a b c)⁻¹ := by
  change paperComm (paperComm b a) c = _
  rw [paperComm_swap a b]
  simpa only [zpow_neg_one] using
    comm_zpow_of_left_mem_gamma2 h4 (comm_mem_gamma_two a b) c (-1)

theorem triple_mul_second (h4 : gamma G 4 = ⊥) (a b b' c : G) :
    triple a (b * b') c = triple a b c * triple a b' c := by
  rw [triple_swap h4 (b * b') a, triple_mul_first h4, mul_inv_rev,
    triple_swap h4 a b, triple_swap h4 a b', inv_inv, inv_inv]
  exact (gamma3_commutes h4 (triple_mem_gamma3 a b' c) _).eq

theorem triple_mul_third (h4 : gamma G 4 = ⊥) (a b c c' : G) :
    triple a b (c * c') = triple a b c * triple a b c' :=
  comm_gamma2_mul_right h4 (comm_mem_gamma_two a b) c c'

def tripleFirstHom (h4 : gamma G 4 = ⊥) (b c : G) : G →* G where
  toFun a := triple a b c
  map_one' := by simp [triple, paperComm]
  map_mul' a a' := triple_mul_first h4 a a' b c

def tripleSecondHom (h4 : gamma G 4 = ⊥) (a c : G) : G →* G where
  toFun b := triple a b c
  map_one' := by simp [triple, paperComm]
  map_mul' b b' := triple_mul_second h4 a b b' c

def tripleThirdHom (h4 : gamma G 4 = ⊥) (a b : G) : G →* G where
  toFun c := triple a b c
  map_one' := by simp [triple, paperComm]
  map_mul' c c' := triple_mul_third h4 a b c c'

theorem triple_zpow_first (h4 : gamma G 4 = ⊥) (a b c : G) (n : ℤ) :
    triple (a ^ n) b c = triple a b c ^ n := (tripleFirstHom h4 b c).map_zpow a n

theorem triple_zpow_second (h4 : gamma G 4 = ⊥) (a b c : G) (n : ℤ) :
    triple a (b ^ n) c = triple a b c ^ n := (tripleSecondHom h4 a c).map_zpow b n

theorem triple_zpow_third (h4 : gamma G 4 = ⊥) (a b c : G) (n : ℤ) :
    triple a b (c ^ n) = triple a b c ^ n := (tripleThirdHom h4 a b).map_zpow c n

theorem triple_period_first (h4 : gamma G 4 = ⊥) (a b c : G) (d : ℕ)
    (ha : a ^ d ∈ gamma G 2) : triple a b c ^ d = 1 := by
  change (tripleFirstHom h4 b c a) ^ d = 1
  rw [← (tripleFirstHom h4 b c).map_pow]
  exact triple_eq_one_of_first_mem_gamma2 h4 ha b c

theorem triple_period_second (h4 : gamma G 4 = ⊥) (a b c : G) (d : ℕ)
    (hb : b ^ d ∈ gamma G 2) : triple a b c ^ d = 1 := by
  change (tripleSecondHom h4 a c b) ^ d = 1
  rw [← (tripleSecondHom h4 a c).map_pow]
  exact triple_eq_one_of_second_mem_gamma2 h4 a hb c

theorem triple_period_third (h4 : gamma G 4 = ⊥) (a b c : G) (d : ℕ)
    (hc : c ^ d ∈ gamma G 2) : triple a b c ^ d = 1 := by
  change (tripleThirdHom h4 a b c) ^ d = 1
  rw [← (tripleThirdHom h4 a b).map_pow]
  exact triple_eq_one_of_third_mem_gamma2 h4 a b hc

end GammaFour
