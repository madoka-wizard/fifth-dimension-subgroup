import GammaFour.WordNormalization
import GammaFour.TaharaMatrixLift
import GammaFour.CommutativeProducts

namespace GammaFour

variable {G : Type*} [Group G]

def comm2 (x y : G) : gamma G 2 := ⟨paperComm x y, comm_mem_gamma_two x y⟩

def commRightHom (h4 : gamma G 4 = ⊥) (y : G) : gamma G 2 →* gamma G 2 where
  toFun x := comm2 x y
  map_one' := Subtype.ext (Tahara.commR_one_left y)
  map_mul' x z := Subtype.ext (comm_gamma2_mul_left h4 x.property z.property y)

theorem zpow_eq_of_modEq {M : Type*} [Group M] {x : M} {d a b : ℤ}
    (hd : x ^ d = 1) (h : Int.ModEq d a b) : x ^ a = x ^ b := by
  have hh := zpow_eq_one_of_period_dvd hd h.dvd
  rw [zpow_sub, mul_inv_eq_one] at hh
  exact hh.symm

theorem comm_power_coordinates (h4 : gamma G 4 = ⊥) (C : TaharaData G)
    (i j : Fin C.s) :
    letI := gamma2CommGroup h4
    comm2 (C.x j ^ C.d j) (C.x i) =
      ∏ k, comm2 (C.y k) (C.x i) ^ C.b j k := by
  letI := gamma2CommGroup h4
  let X : gamma G 2 := ⟨C.x j ^ C.d j, C.x_power_mem j⟩
  let Y (k : Fin C.t) : gamma G 2 := ⟨C.y k, C.y_mem k⟩
  let Z (l : Fin C.r) : gamma G 2 :=
    ⟨C.z l, Tahara.gamma_antitone (by decide : 2 ≤ 3) (C.z_mem l)⟩
  have hx : X = (∏ k, Y k ^ C.b j k) * (∏ l, Z l ^ C.c j l) := by
    rw [← Tahara.orderedProduct_eq_finset_prod, ← Tahara.orderedProduct_eq_finset_prod]
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, Tahara.CyclicCoordinates.coe_orderedProduct_subgroup,
      Subgroup.coe_zpow] using coordinate_x_power h4 C j
  have hz (l : Fin C.r) : commRightHom h4 (C.x i) (Z l) = 1 :=
    Subtype.ext (gamma3_central h4 (C.z_mem l) (C.x i))
  have hh := congrArg (commRightHom h4 (C.x i)) hx
  simpa only [map_mul, map_prod, map_zpow, hz, one_zpow, Finset.prod_const_one, mul_one]
    using hh

theorem mixed_comm_period_e (h4 : gamma G 4 = ⊥) (C : TaharaData G)
    (i : Fin C.s) (k : Fin C.t) : comm2 (C.y k) (C.x i) ^ (C.e k : ℤ) = 1 := by
  apply Subtype.ext
  change paperComm (C.y k) (C.x i) ^ (C.e k : ℤ) = 1
  rw [← comm_zpow_of_left_mem_gamma2 h4 (C.y_mem k), zpow_natCast]
  exact gamma3_central h4 (C.y_power_mem k) (C.x i)

theorem mixed_comm_period_d (h4 : gamma G 4 = ⊥) (C : TaharaData G)
    (i : Fin C.s) (k : Fin C.t) : comm2 (C.y k) (C.x i) ^ (C.d i : ℤ) = 1 := by
  apply Subtype.ext
  change paperComm (C.y k) (C.x i) ^ (C.d i : ℤ) = 1
  rw [← comm_gamma2_zpow_right h4 (C.y_mem k), zpow_natCast]
  exact Tahara.commR_eq_one_iff_commute.mpr
    (gamma2_commutative h4 (C.y_mem k) (C.x_power_mem i))

/-- Each column congruence kills its collected commutator product. -/
theorem column_power_product (h4 : gamma G 4 = ⊥) (C : TaharaData G)
    {N : Matrix (Fin C.s) (Fin C.s) ℤ}
    (W : LiftWitness (fun i => (C.d i : ℤ)) (fun k => (C.e k : ℤ)) C.b N)
    (i : Fin C.s) :
    letI := gamma2CommGroup h4
    (∏ j, comm2 (C.x j ^ C.d j) (C.x i) ^ W.a j i) = 1 := by
  letI := gamma2CommGroup h4
  simp_rw [comm_power_coordinates h4 C, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro k _
  rw [← zpow_sum]
  rw [zpow_eq_of_modEq (mixed_comm_period_e h4 C i k) (W.column i k)]
  exact zpow_eq_one_of_period_dvd (mixed_comm_period_d h4 C i k) (dvd_mul_right _ _)

/-- The full collection identity: the normalized word is an explicit
product of triple commutators, for every integral lift witness. -/
theorem word_as_triple_product (h4 : gamma G 4 = ⊥)
    (C : TaharaData G) (P : TaharaParameters C.s C.t) (hP : Satisfies C P)
    (W : LiftWitness (fun i => (C.d i : ℤ)) (fun k => (C.e k : ℤ)) C.b
      (pairMatrix C P)) :
    word C P = Tahara.orderedProduct (fun i => Tahara.orderedProduct (fun j =>
      triple (C.x i) (C.x j) (C.x i) ^ (-(W.a i j * B2 (C.d i))))) := by
  letI := gamma2CommGroup h4
  let T (i j : Fin C.s) : gamma G 2 :=
    ⟨triple (C.x i) (C.x j) (C.x i),
      Tahara.gamma_antitone (by decide : 2 ≤ 3) (triple_mem_gamma3 _ _ _)⟩
  have factor (i j : Fin C.s) :
      comm2 (C.x i ^ C.d i) (C.x j) ^ W.a i j =
        comm2 (C.x i) (C.x j) ^ ((C.d i : ℤ) * W.a i j) *
          T i j ^ (W.a i j * B2 (C.d i)) := by
    have hc : comm2 (C.x i ^ C.d i) (C.x j) =
        comm2 (C.x i) (C.x j) ^ (C.d i : ℤ) * T i j ^ B2 (C.d i) := by
      apply Subtype.ext
      simpa only [Subgroup.coe_mul, Subgroup.coe_zpow, zpow_natCast]
        using comm_zpow_left_classThree h4 (C.x i) (C.x j) (C.d i)
    rw [hc, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (B2 _) (W.a i j)]
  have total : (∏ i, ∏ j, comm2 (C.x i ^ C.d i) (C.x j) ^ W.a i j) = 1 := by
    rw [Finset.prod_comm]
    exact Finset.prod_eq_one (fun i _ => column_power_product h4 C W i)
  simp_rw [factor, Finset.prod_mul_distrib] at total
  have paired := alternating_product_pairs (fun i j => comm2 (C.x i) (C.x j))
    (fun i j => Subtype.ext (paperComm_swap _ _))
    (fun i => Subtype.ext (Tahara.commR_self _))
    (fun i j => (C.d i : ℤ) * W.a i j)
  rw [paired] at total
  have exponent (p : Tahara.StrictPair C.s) :
      (C.d p.i : ℤ) * W.a p.i p.j - (C.d p.j : ℤ) * W.a p.j p.i =
        P.u p * (C.d p.j : ℤ) := by
    rw [W.pair, pairMatrix_upper C P p.i p.j p.property]
    exact mul_comm _ _
  simp_rw [exponent] at total
  have collected : (∏ p : Tahara.StrictPair C.s,
      comm2 (C.x p.i) (C.x p.j) ^ (P.u p * (C.d p.j : ℤ))) =
        ∏ i, ∏ j, T i j ^ (-(W.a i j * B2 (C.d i))) := by
    have hh := congrArg (fun z : gamma G 2 =>
      z * (∏ i, ∏ j, T i j ^ (W.a i j * B2 (C.d i)))⁻¹) total
    simp only [mul_inv_cancel_right, one_mul] at hh
    simpa only [← Finset.prod_inv_distrib, zpow_neg] using hh
  rw [word_normalized h4 C P hP]
  have hh := congrArg (fun x : gamma G 2 => (x : G)) collected
  simp_rw [← Tahara.orderedProduct_eq_finset_prod] at hh
  simpa only [Tahara.CyclicCoordinates.coe_orderedProduct_subgroup, Subgroup.coe_zpow]
    using hh

/-- The only remaining error terms in collecting the normalized word are
the displayed triple-commutator powers. -/
theorem word_eq_one_of_triple_corrections (h4 : gamma G 4 = ⊥)
    (C : TaharaData G) (P : TaharaParameters C.s C.t) (hP : Satisfies C P)
    (W : LiftWitness (fun i => (C.d i : ℤ)) (fun k => (C.e k : ℤ)) C.b
      (pairMatrix C P))
    (htriple : ∀ i j, triple (C.x i) (C.x j) (C.x i) ^
      (W.a i j * B2 (C.d i)) = 1) : word C P = 1 := by
  rw [word_as_triple_product h4 C P hP W]
  simp [Tahara.orderedProduct, zpow_neg, htriple]

end GammaFour
