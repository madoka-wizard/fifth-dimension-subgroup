import Tahara.Recovery

/-!
# The fixed-base Tahara word

The factors live in `gamma G 3`, which is abelian under the class-four
hypothesis.  This makes the integer parameter dependence genuinely additive.
-/

namespace Tahara

variable {G : Type*} [Group G]

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

/-! ## Rewriting the theorem's word with fixed bases -/

/-- The fixed group element underlying the first family of word factors. -/
def commPowerBase (p : StrictPair C.s) : gamma G 3 := by
  refine ⟨commR (C.x p.i ^ C.d p.i) (C.x p.j), ?_⟩
  apply gamma_commutator_le (G := G) 2 1 (by omega) (by omega)
  exact commR_mem_commutator (C.x_power_mem p.i) (Subgroup.mem_top _)

def yyBase (p : StrictPair C.t) : gamma G 3 :=
  ⟨(yyCommutator C p : G),
    gamma_antitone (G := G) (by omega : 3 ≤ 4) (yyCommutator C p).2⟩

def tripleBase (q : WeakTriple C.s) : gamma G 3 :=
  ⟨(triplePowerCommutator C q : G),
    gamma_antitone (G := G) (by omega : 3 ≤ 4)
      (triplePowerCommutator C q).2⟩

/-- Tahara's word rewritten with parameter-independent group elements as its
bases.  It is valued in the actual subgroup `gamma G 3`; under the class-four
hypothesis this subgroup is abelian, so this word is additive in `P`. -/
def fixedBaseWord (P : Parameters C.s C.t) : gamma G 3 :=
  orderedProduct (fun p : StrictPair C.s =>
      commPowerBase C p ^ (P.u p * (C.dRatio p.i p.j : ℤ))) *
  orderedProduct (fun q : Fin C.s ×ₗ StrictPair C.t =>
      let q' := ofLex q
      let i := q'.1
      let k := q'.2.i
      let l := q'.2.j
      yyBase C q'.2 ^ (C.b i l * P.v i k)) *
  orderedProduct (fun q : WeakTriple C.s => tripleBase C q ^ P.w q)

theorem coe_orderedProduct_subgroup {ι : Type*} [Fintype ι] [LinearOrder ι]
    (H : Subgroup G) (f : ι → H) :
    ((orderedProduct f : H) : G) = orderedProduct (fun i => (f i : G)) := by
  unfold orderedProduct
  simp only [SubmonoidClass.coe_list_prod, List.map_map]
  rfl

theorem x_parameter_power_eq_fixed_power (p : StrictPair C.s) (u : ℤ) :
    C.x p.i ^ (u * (C.d p.j : ℤ)) =
      (C.x p.i ^ C.d p.i) ^
        (u * (C.dRatio p.i p.j : ℤ)) := by
  have hd : (C.d p.i : ℤ) * (C.dRatio p.i p.j : ℤ) = C.d p.j := by
    exact_mod_cast C.d_mul_dRatio p.2.le
  calc
    C.x p.i ^ (u * (C.d p.j : ℤ)) =
        C.x p.i ^ ((C.d p.i : ℤ) *
          (u * (C.dRatio p.i p.j : ℤ))) := by
            congr 1
            calc
              u * (C.d p.j : ℤ) =
                  u * ((C.d p.i : ℤ) * (C.dRatio p.i p.j : ℤ)) := by rw [hd]
              _ = (C.d p.i : ℤ) *
                  (u * (C.dRatio p.i p.j : ℤ)) := by ring
    _ = (C.x p.i ^ (C.d p.i : ℤ)) ^
        (u * (C.dRatio p.i p.j : ℤ)) := zpow_mul _ _ _
    _ = (C.x p.i ^ C.d p.i) ^
        (u * (C.dRatio p.i p.j : ℤ)) := by rw [zpow_natCast]

theorem tahara_first_factor_eq_fixed (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) (u : ℤ) :
    commR (C.x p.i ^ (u * (C.d p.j : ℤ))) (C.x p.j) =
      (commPowerBase C p : G) ^
        (u * (C.dRatio p.i p.j : ℤ)) := by
  rw [x_parameter_power_eq_fixed_power C p u]
  exact commR_zpow_left_of_mem_gamma2 hclass (C.x_power_mem p.i) _

/-- The ordered word appearing in the theorem is exactly the fixed-base word. -/
theorem taharaWord_eq_fixedBaseWord (hclass : gamma G 5 = ⊥)
    (P : Parameters C.s C.t) :
    taharaWord C P = (fixedBaseWord C P : G) := by
  unfold taharaWord fixedBaseWord
  simp only [Subgroup.coe_mul]
  rw [coe_orderedProduct_subgroup (gamma G 3),
    coe_orderedProduct_subgroup (gamma G 3),
    coe_orderedProduct_subgroup (gamma G 3)]
  simp_rw [tahara_first_factor_eq_fixed C hclass]
  rfl

theorem fixedBaseWord_add (hclass : gamma G 5 = ⊥)
    (P Q : Parameters C.s C.t) :
    fixedBaseWord C (P + Q) = fixedBaseWord C P * fixedBaseWord C Q := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  simp only [fixedBaseWord, Parameters.add_u, Parameters.add_v, Parameters.add_w,
    add_mul, mul_add, zpow_add]
  repeat' rw [orderedProduct_eq_finset_prod]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

theorem fixedBaseWord_neg (hclass : gamma G 5 = ⊥)
    (P : Parameters C.s C.t) :
    fixedBaseWord C (-P) = (fixedBaseWord C P)⁻¹ := by
  have hzero : fixedBaseWord C (P + -P) = 1 := by
    simp [fixedBaseWord, orderedProduct]
  rw [fixedBaseWord_add C hclass] at hzero
  exact eq_inv_of_mul_eq_one_right hzero

/-! ## Recovery values of the seven relation families -/

theorem recoveryHom_alphaFreeZ (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) :
    recoveryHom C D hclass (alphaFreeZ C D i j) =
      freeZRecoveryHom C hclass (fun l => C.alpha i j l) := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [alphaFreeZ, map_sum]
  simp only [map_zsmul, recoveryHom_freeZUnit, freeZRecoveryHom]
  change (∑ l, C.alpha i j l •
      Additive.ofMul (⟨C.z l, C.z_mem l⟩ : gamma G 3)) =
    (Fintype.linearCombination ℤ (fun l =>
      Additive.ofMul (⟨C.z l, C.z_mem l⟩ : gamma G 3)))
        (fun l => C.alpha i j l)
  rw [Fintype.linearCombination_apply]

theorem commPowerBase_additive (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Additive.ofMul (commPowerBase C p) =
      freeZRecoveryHom C hclass (fun l => C.alpha p.i p.j l) +
        gammaFourToGammaThree (Additive.ofMul (commPowerRemainder C p)) := by
  apply Additive.ext
  simp only [toMul_ofMul, toMul_add]
  apply Subtype.ext
  change commR (C.x p.i ^ C.d p.i) (C.x p.j) =
    (((freeZRecoveryHom C hclass
      (fun l => C.alpha p.i p.j l)).toMul : gamma G 3) : G) *
      (commPowerRemainder C p : G)
  rw [freeZRecoveryHom_toMul C hclass]
  exact comm_power_eq_structure_mul_remainder C hclass p

theorem recoveryHom_relationI (hclass : gamma G 5 = ⊥) (l : Fin C.r) :
    recoveryHom C D hclass (relationI C D l) = 0 := by
  rw [relationI, map_sub, map_zsmul, recoveryHom_freeZUnit,
    recoveryHom_centralElement]
  rw [← ofMul_zpow]
  have hz : gammaFourToGammaThree
      (Additive.ofMul (zPowerRemainder C l)) =
      Additive.ofMul
        ((⟨C.z l, C.z_mem l⟩ : gamma G 3) ^ (C.f l : ℤ)) := by
    apply Additive.ext
    apply Subtype.ext
    change C.z l ^ C.f l = C.z l ^ (C.f l : ℤ)
    rw [zpow_natCast]
  rw [hz, sub_self]

theorem recoveryHom_relationII (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    recoveryHom C D hclass (relationII C D p) =
      -(C.dRatio p.i p.j : ℤ) • Additive.ofMul (commPowerBase C p) := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [relationII]
  simp only [Bmixed, Cxz, alphaXZ, map_sub, map_add, map_sum, map_zsmul,
    recoveryHom_cubicUnit,
    recoveryHom_mixedUnit, recoveryHom_quarticUnit, recoveryHom_xzUnit,
    recoveryHom_centralElement, smul_zero, sub_zero, zero_sub, add_zero,
    Finset.sum_const_zero]
  rw [recoveryHom_alphaFreeZ C D hclass]
  rw [commPowerBase_additive C hclass p]
  module

theorem recoveryHom_Bmixed (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) : recoveryHom C D hclass (Bmixed C D i j) = 0 := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [Bmixed, map_sum]
  simp only [map_zsmul, recoveryHom_mixedUnit, smul_zero,
    Finset.sum_const_zero]

theorem recoveryHom_Bxxy (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (p : WeakPair C.s) :
    recoveryHom C D hclass (Bxxy C D i p) = 0 := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [Bxxy, map_sum]
  simp only [map_zsmul, recoveryHom_xxyUnit, smul_zero,
    Finset.sum_const_zero]

theorem recoveryHom_Cxz (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) : recoveryHom C D hclass (Cxz C D i j) = 0 := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [Cxz, map_sum]
  simp only [map_zsmul, recoveryHom_xzUnit, smul_zero,
    Finset.sum_const_zero]

theorem recoveryHom_DeltaXZ (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) (i : Fin C.s) :
    recoveryHom C D hclass (DeltaXZ C D k i) = 0 := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [DeltaXZ, map_sum]
  simp only [map_zsmul, recoveryHom_xzUnit, smul_zero,
    Finset.sum_const_zero]

theorem recoveryHom_alphaXZ (hclass : gamma G 5 = ⊥)
    (i j a : Fin C.s) :
    recoveryHom C D hclass (alphaXZ C D i j a) = 0 := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [alphaXZ, map_sum]
  simp only [map_zsmul, recoveryHom_xzUnit, smul_zero,
    Finset.sum_const_zero]

theorem recoveryHom_Byy (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    recoveryHom C D hclass (Byy C D i k) = 0 := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [Byy, map_sum]
  simp only [map_zsmul, recoveryHom_yyUnit, smul_zero,
    Finset.sum_const_zero]

noncomputable def centralKRecoveryValue (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) : Additive (gamma G 3) := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  exact ∑ l, if h : k < l then
    C.b i l • Additive.ofMul (yyBase C (StrictPair.mk k l h)) else 0

theorem recoveryHom_centralK (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    recoveryHom C D hclass (centralK C D i k) =
      centralKRecoveryValue C hclass i k := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [centralK, map_sum]
  unfold centralKRecoveryValue
  apply Finset.sum_congr rfl
  intro l _
  split
  next h =>
    rw [map_zsmul, recoveryHom_centralElement]
    rfl
  next h => rw [map_zero]

theorem recoveryHom_relationIII (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    recoveryHom C D hclass (relationIII C D i k) =
      -(centralKRecoveryValue C hclass i k) := by
  rw [relationIII]
  simp only [map_sub, map_add, map_zsmul, recoveryHom_mixedUnit,
    recoveryHom_xxyUnit, recoveryHom_Byy, smul_zero, zero_add, zero_sub]
  rw [recoveryHom_centralK C D hclass]
  simp only [neg_zero, zero_sub]

theorem recoveryHom_relationIV (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    recoveryHom C D hclass (relationIV C D i k) = 0 := by
  rw [relationIV]
  simp only [map_sub, map_zsmul, recoveryHom_mixedUnit,
    recoveryHom_DeltaXZ, smul_zero, zero_sub]
  simp only [neg_zero]

theorem recoveryHom_relationV (hclass : gamma G 5 = ⊥)
    (q : WeakTriple C.s) :
    recoveryHom C D hclass (relationV C D q) =
      -Additive.ofMul (tripleBase C q) := by
  rw [relationV]
  simp only [map_sub, map_add, map_zsmul, recoveryHom_cubicUnit,
    recoveryHom_quarticUnit, recoveryHom_Bxxy, recoveryHom_alphaXZ,
    recoveryHom_centralElement, smul_zero, zero_add, sub_zero, zero_sub]
  rfl

theorem recoveryHom_relationVI (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    recoveryHom C D hclass (relationVI C D q) = 0 := by
  rw [relationVI]
  simp only [map_sub, map_add, map_zsmul, recoveryHom_cubicUnit,
    recoveryHom_quarticUnit, recoveryHom_Bxxy, recoveryHom_alphaXZ,
    smul_zero, zero_add, sub_zero]

theorem recoveryHom_relationVII (hclass : gamma G 5 = ⊥)
    (q : DoublePrimeTriple C.s) :
    recoveryHom C D hclass (relationVII C D q) = 0 := by
  rw [relationVII]
  simp only [map_sub, map_add, map_zsmul, recoveryHom_cubicUnit,
    recoveryHom_quarticUnit, recoveryHom_Bxxy, smul_zero, zero_add, sub_zero]

/-! ## Reassembling the recovered families into the fixed-base word -/

theorem sum_fin_strictPair_first {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : StrictPair n → M) :
    (∑ k : Fin n, ∑ l : Fin n,
      if h : k < l then F (StrictPair.mk k l h) else 0) =
      ∑ p : StrictPair n, F p := by
  classical
  calc
    (∑ k : Fin n, ∑ l : Fin n,
        if h : k < l then F (StrictPair.mk k l h) else 0) =
        ∑ k : Fin n, ∑ p : StrictPair n,
          if k = p.i then F p else 0 := by
            apply Finset.sum_congr rfl
            intro k _
            exact (sum_strictPair_first k F).symm
    _ = ∑ p : StrictPair n, ∑ k : Fin n,
          if k = p.i then F p else 0 := Finset.sum_comm
    _ = ∑ p : StrictPair n, F p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_eq_single p.i]
      · simp
      · intro k _ hk
        simp [hk]
      · simp

/-- Contribution of the central `κ` corrections before reindexing it by
strict Y-pairs. -/
noncomputable def centralKParameterSum (hclass : gamma G 5 = ⊥)
    (P : Parameters C.s C.t) : Additive (gamma G 3) := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  exact ∑ ik : Fin C.s × Fin C.t,
    P.v ik.1 ik.2 • centralKRecoveryValue C hclass ik.1 ik.2

/-- The same contribution written in the order used by `fixedBaseWord`. -/
noncomputable def yyParameterSum (hclass : gamma G 5 = ⊥)
    (P : Parameters C.s C.t) : Additive (gamma G 3) := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  exact ∑ q : Fin C.s ×ₗ StrictPair C.t,
    let q' := ofLex q
    (C.b q'.1 q'.2.j * P.v q'.1 q'.2.i) •
      Additive.ofMul (yyBase C q'.2)

theorem centralKParameterSum_eq_yyParameterSum
    (hclass : gamma G 5 = ⊥) (P : Parameters C.s C.t) :
    centralKParameterSum C hclass P = yyParameterSum C hclass P := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  unfold centralKParameterSum centralKRecoveryValue yyParameterSum
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.smul_sum]
  simp only [smul_dite, smul_zero, smul_smul]
  have hleft :
      (∑ i : Fin C.s, ∑ k : Fin C.t, ∑ l : Fin C.t,
        if h : k < l then
          (P.v i k * C.b i l) •
            Additive.ofMul (yyBase C (StrictPair.mk k l h)) else 0) =
      ∑ i : Fin C.s, ∑ p : StrictPair C.t,
        (P.v i p.i * C.b i p.j) • Additive.ofMul (yyBase C p) := by
    apply Finset.sum_congr rfl
    intro i _
    exact sum_fin_strictPair_first (fun p : StrictPair C.t =>
      (P.v i p.i * C.b i p.j) • Additive.ofMul (yyBase C p))
  rw [hleft]
  let e : (Fin C.s × StrictPair C.t) ≃ (Fin C.s ×ₗ StrictPair C.t) := toLex
  rw [show (∑ i : Fin C.s, ∑ p : StrictPair C.t,
      (P.v i p.i * C.b i p.j) • Additive.ofMul (yyBase C p)) =
      ∑ x : Fin C.s × StrictPair C.t,
        (P.v x.1 x.2.i * C.b x.1 x.2.j) •
          Additive.ofMul (yyBase C x.2) by rw [Fintype.sum_prod_type]]
  apply Fintype.sum_equiv e
  intro x
  simp only [e, ofLex_toLex]
  rw [mul_comm]

/-- Additive expansion of the three factors of `fixedBaseWord`. -/
noncomputable def fixedBaseWordCoordinateSum (hclass : gamma G 5 = ⊥)
    (P : Parameters C.s C.t) : Additive (gamma G 3) := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  exact
    (∑ p : StrictPair C.s,
      (P.u p * (C.dRatio p.i p.j : ℤ)) •
        Additive.ofMul (commPowerBase C p)) +
    yyParameterSum C hclass P +
    (∑ q : WeakTriple C.s,
      P.w q • Additive.ofMul (tripleBase C q))

theorem ofMul_fixedBaseWord_eq_coordinateSum (hclass : gamma G 5 = ⊥)
    (P : Parameters C.s C.t) :
    Additive.ofMul (fixedBaseWord C P) =
      fixedBaseWordCoordinateSum C hclass P := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  unfold fixedBaseWord fixedBaseWordCoordinateSum yyParameterSum
  repeat' rw [orderedProduct_eq_finset_prod]
  simp only [ofMul_mul, ofMul_prod, ofMul_zpow]

/-- J4: every relation combination recovers the inverse of the fixed-base
word.  The family-I coefficients cancel completely. -/
theorem recoveryHom_relationCombination (hclass : gamma G 5 = ⊥)
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t) :
    recoveryHom C D hclass (relationCombination C D lambda P) =
      -Additive.ofMul (fixedBaseWord C P) := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, recoveryHom_relationI,
    recoveryHom_relationII, recoveryHom_relationIII, recoveryHom_relationIV,
    recoveryHom_relationV, recoveryHom_relationVI, recoveryHom_relationVII,
    smul_zero, Finset.sum_const_zero, zero_add]
  rw [ofMul_fixedBaseWord_eq_coordinateSum C hclass]
  unfold fixedBaseWordCoordinateSum
  rw [← centralKParameterSum_eq_yyParameterSum C hclass P]
  unfold centralKParameterSum
  simp only [add_zero, smul_neg, smul_smul, neg_smul,
    Finset.sum_neg_distrib, neg_add_rev]
  abel

end CyclicCoordinates

end Tahara
