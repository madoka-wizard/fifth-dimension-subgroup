import Tahara.Admissibility

/-!
# Exact recovery of group elements from Tahara coordinates

The map in this file retains only the free weight-three coordinates and the
actual fourth-layer component.  Its codomain is the additive form of
`gamma G 3`; commutativity follows from the class-four hypothesis.
-/

namespace Tahara

variable {G : Type*} [Group G]

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

set_option maxHeartbeats 10000

/-- Evaluate the integral `z`-coordinates in the abelian group `gamma G 3`. -/
noncomputable def freeZRecoveryHom (hclass : gamma G 5 = ⊥) :
    (Fin C.r → ℤ) →+ Additive (gamma G 3) := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  exact (Fintype.linearCombination ℤ (fun l =>
    Additive.ofMul (⟨C.z l, C.z_mem l⟩ : gamma G 3))).toAddMonoidHom

/-- Inclusion of the actual fourth lower-central layer into the third. -/
def gammaFourToGammaThree :
    Additive (gamma G 4) →+ Additive (gamma G 3) :=
  (Subgroup.inclusion (gamma_antitone (G := G) (by omega : 3 ≤ 4))).toAdditiveLeft

def freeZProjectionAdd :
    CoordinateModule C D →+ (Fin C.r → ℤ) where
  toFun := CoordinateModule.freeZ C D
  map_zero' := rfl
  map_add' _ _ := rfl

def centralProjectionAdd :
    CoordinateModule C D →+ CentralCoordinates D where
  toFun := CoordinateModule.central C D
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Recover the group element represented by the two group-coordinate blocks. -/
noncomputable def recoveryHom (hclass : gamma G 5 = ⊥) :
    CoordinateModule C D →+ Additive (gamma G 3) := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  exact
    (freeZRecoveryHom C hclass).comp
        (freeZProjectionAdd C D) +
      ((gammaFourToGammaThree (G := G)).comp
        (centralCoordinatesToGammaFour D)).comp
          (centralProjectionAdd C D)

theorem recoveryHom_apply (hclass : gamma G 5 = ⊥)
    (e : CoordinateModule C D) :
    recoveryHom C D hclass e =
      freeZRecoveryHom C hclass (CoordinateModule.freeZ C D e) +
        gammaFourToGammaThree
          (centralCoordinatesToGammaFour D (CoordinateModule.central C D e)) :=
  rfl

theorem freeZRecoveryHom_toMul (hclass : gamma G 5 = ⊥)
    (a : Fin C.r → ℤ) :
    ((freeZRecoveryHom C hclass a).toMul : G) =
      orderedProduct (fun l => C.z l ^ a l) := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  change ((((Fintype.linearCombination ℤ (fun l =>
      Additive.ofMul (⟨C.z l, C.z_mem l⟩ : gamma G 3))) a).toMul :
        gamma G 3) : G) = _
  rw [Fintype.linearCombination_apply]
  change (↑(∏ l, (⟨C.z l, C.z_mem l⟩ : gamma G 3) ^ a l) : G) = _
  rw [← orderedProduct_eq_finset_prod]
  unfold orderedProduct
  simp only [SubmonoidClass.coe_list_prod, List.map_map]
  have hf :
      (Subtype.val ∘ fun l =>
        (⟨C.z l, C.z_mem l⟩ : gamma G 3) ^ a l) =
      (fun l => C.z l ^ a l) := by
    funext l
    change (gamma G 3).subtype
      ((⟨C.z l, C.z_mem l⟩ : gamma G 3) ^ a l) = _
    rw [map_zpow]
    rfl
  rw [hf]

@[simp]
theorem recoveryHom_freeZUnit (hclass : gamma G 5 = ⊥) (l : Fin C.r) :
    recoveryHom C D hclass (CoordinateModule.freeZUnit C D l) =
      Additive.ofMul (⟨C.z l, C.z_mem l⟩ : gamma G 3) := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [recoveryHom_apply]
  simp only [CoordinateModule.freeZUnit, CoordinateModule.freeZ_mk,
    CoordinateModule.central_mk, map_zero, add_zero, freeZRecoveryHom]
  change (Fintype.linearCombination ℤ (fun j =>
    Additive.ofMul (⟨C.z j, C.z_mem j⟩ : gamma G 3))) (Pi.single l 1) = _
  rw [Fintype.linearCombination_apply_single, one_smul]

@[simp]
theorem recoveryHom_centralElement (hclass : gamma G 5 = ⊥)
    (h : gamma G 4) :
    recoveryHom C D hclass (CoordinateModule.centralElement C D h) =
      gammaFourToGammaThree (Additive.ofMul h) := by
  rw [recoveryHom_apply]
  simp only [CoordinateModule.centralElement, CoordinateModule.freeZ_mk,
    CoordinateModule.central_mk, map_zero, zero_add,
    centralCoordinatesToGammaFour_of_actual]

@[simp]
theorem recoveryHom_cubicUnit (hclass : gamma G 5 = ⊥)
    (q : WeakTriple C.s) :
    recoveryHom C D hclass (CoordinateModule.cubicUnit C D q) = 0 := by
  rw [recoveryHom_apply]
  simp [CoordinateModule.cubicUnit]

@[simp]
theorem recoveryHom_mixedUnit (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    recoveryHom C D hclass (CoordinateModule.mixedUnit C D i k) = 0 := by
  rw [recoveryHom_apply]
  simp [CoordinateModule.mixedUnit]

@[simp]
theorem recoveryHom_quarticUnit (hclass : gamma G 5 = ⊥)
    (q : WeakQuadruple C.s) :
    recoveryHom C D hclass (CoordinateModule.quarticUnit C D q) = 0 := by
  rw [recoveryHom_apply]
  simp [CoordinateModule.quarticUnit]

@[simp]
theorem recoveryHom_xxyUnit (hclass : gamma G 5 = ⊥)
    (p : WeakPair C.s) (k : Fin C.t) :
    recoveryHom C D hclass (CoordinateModule.xxyUnit C D p k) = 0 := by
  rw [recoveryHom_apply]
  simp [CoordinateModule.xxyUnit]

@[simp]
theorem recoveryHom_xzUnit (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (l : Fin C.r) :
    recoveryHom C D hclass (CoordinateModule.xzUnit C D i l) = 0 := by
  rw [recoveryHom_apply]
  simp [CoordinateModule.xzUnit]

@[simp]
theorem recoveryHom_yyUnit (hclass : gamma G 5 = ⊥)
    (p : WeakPair C.t) :
    recoveryHom C D hclass (CoordinateModule.yyUnit C D p) = 0 := by
  rw [recoveryHom_apply]
  simp [CoordinateModule.yyUnit]

set_option maxHeartbeats 800000 in
theorem coordinateModule_eq_group_blocks_of_visible
    (e : CoordinateModule C D) (h : VisibleCoordinatesZero C D e) :
    e =
      (∑ l, CoordinateModule.freeZ C D e l •
        CoordinateModule.freeZUnit C D l) +
      (∑ m, ((CoordinateModule.central C D e m).val : ℤ) •
        CoordinateModule.centralElement C D (D.generator m)) := by
  classical
  rcases h with ⟨hc, hv, hq, hm, hn, hs⟩
  have hc' : CoordinateModule.cubic C D e = 0 := by
    funext q
    simpa only [cubicAt_apply] using hc q
  have hv' : CoordinateModule.mixed C D e = 0 := by
    funext i k
    simpa only [mixedAt_apply] using hv i k
  have hq' : CoordinateModule.quartic C D e = 0 := by
    funext q
    simpa only [quarticAt_apply] using hq q
  have hm' : CoordinateModule.xxy C D e = 0 := by
    funext p k
    simpa only [xxyAt_apply] using hm p k
  have hn' : CoordinateModule.xz C D e = 0 := by
    funext i l
    simpa only [xzAt_apply] using hn i l
  have hs' : CoordinateModule.yy C D e = 0 := by
    funext p
    simpa only [yyAt_apply] using hs p
  have he := coordinateModule_eq_sum_units C D e
  rw [hc', hv', hq', hm', hn', hs'] at he
  simpa only [Pi.zero_apply, ZMod.val_zero, Int.ofNat_zero, zero_smul,
    Finset.sum_const_zero, zero_add, add_zero] using he

theorem Phi_freeZUnit_eq_theta3 (l : Fin C.r) :
    Phi C D (CoordinateModule.freeZUnit C D l) =
      theta3 G (Additive.ofMul (⟨C.z l, C.z_mem l⟩ : gamma G 3)) := by
  rw [Phi_freeZUnit]
  rfl

theorem Phi_centralElement_eq_theta3 (h : gamma G 4) :
    Phi C D (CoordinateModule.centralElement C D h) =
      theta3 G (gammaFourToGammaThree (Additive.ofMul h)) := by
  rw [Phi_centralElement, centralImageHom_apply]
  change quotient35Of (delta G (h : G)) _ =
    theta3 G (Additive.ofMul
      (⟨(h : G), gamma_antitone (G := G) (by omega : 3 ≤ 4) h.2⟩ :
        gamma G 3))
  rw [theta3_apply]
  rfl

set_option maxHeartbeats 800000 in
/-- On the kernel of the six visible coordinate blocks, `Phi` is exactly
the degree-three Magnus map applied to the recovered group element. -/
theorem Phi_eq_theta3_recovery_of_visible (hclass : gamma G 5 = ⊥)
    (e : CoordinateModule C D) (h : VisibleCoordinatesZero C D e) :
    Phi C D e = theta3 G (recoveryHom C D hclass e) := by
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [coordinateModule_eq_group_blocks_of_visible C D e h]
  simp only [map_add, map_sum, map_zsmul]
  simp only [Phi_freeZUnit_eq_theta3, Phi_centralElement_eq_theta3,
    recoveryHom_freeZUnit, recoveryHom_centralElement]

/-- The coordinate representative attached to an actual element of `gamma₃`:
bounded `z`-coordinates followed by its exact fourth-layer remainder. -/
noncomputable def canonicalCoordinate (g : gamma G 3) : CoordinateModule C D :=
  CoordinateModule.mk C D 0 0 (fun l => (zExponent C g l).val) 0 0 0 0
    (CoordinateModule.centralCoordinatesOf D (zRemainder C g))

theorem canonicalCoordinate_visible (g : gamma G 3) :
    VisibleCoordinatesZero C D (canonicalCoordinate C D g) := by
  constructor
  · intro q; rfl
  constructor
  · intro i k; rfl
  constructor
  · intro q; rfl
  constructor
  · intro p k; rfl
  constructor
  · intro i l; rfl
  · intro p; rfl

theorem recoveryHom_canonicalCoordinate (hclass : gamma G 5 = ⊥)
    (g : gamma G 3) :
    recoveryHom C D hclass (canonicalCoordinate C D g) = Additive.ofMul g := by
  classical
  letI : CommGroup (gamma G 3) := gamma3CommGroup hclass
  rw [recoveryHom_apply]
  simp only [canonicalCoordinate, CoordinateModule.freeZ_mk,
    CoordinateModule.central_mk, centralCoordinatesToGammaFour_of_actual,
    freeZRecoveryHom]
  change (Fintype.linearCombination ℤ (fun l =>
      Additive.ofMul (⟨C.z l, C.z_mem l⟩ : gamma G 3)))
        (fun l => ((zExponent C g l).val : ℤ)) +
      gammaFourToGammaThree (Additive.ofMul (zRemainder C g)) =
    Additive.ofMul g
  rw [Fintype.linearCombination_apply]
  apply Additive.ext
  change
    (∏ l, (⟨C.z l, C.z_mem l⟩ : gamma G 3) ^
      ((zExponent C g l).val : ℤ)) *
        (gammaFourToGammaThree (Additive.ofMul (zRemainder C g))).toMul = g
  have hzword :
      (∏ l, (⟨C.z l, C.z_mem l⟩ : gamma G 3) ^
        ((zExponent C g l).val : ℤ)) =
        (⟨zWord C (zExponent C g), zWord_mem_gamma3 C _⟩ : gamma G 3) := by
    rw [← orderedProduct_eq_finset_prod]
    simp_rw [zpow_natCast]
    apply Subtype.ext
    unfold zWord orderedProduct
    simp only [SubmonoidClass.coe_list_prod, List.map_map]
    have hf :
        (Subtype.val ∘ fun l =>
          (⟨C.z l, C.z_mem l⟩ : gamma G 3) ^ (zExponent C g l).val) =
        (fun l => C.z l ^ (zExponent C g l).val) := by
      funext l
      change (gamma G 3).subtype
        ((⟨C.z l, C.z_mem l⟩ : gamma G 3) ^ (zExponent C g l).val) = _
      rw [map_pow]
      rfl
    rw [hf]
  rw [hzword]
  apply Subtype.ext
  change zWord C (zExponent C g) * (zRemainder C g : G) = (g : G)
  simp only [zRemainder]
  have hcomm := congrArg Subtype.val
    (gamma3_mul_comm hclass
      (⟨zWord C (zExponent C g), zWord_mem_gamma3 C _⟩ : gamma G 3) g)
  change zWord C (zExponent C g) * (g : G) =
    (g : G) * zWord C (zExponent C g) at hcomm
  rw [← mul_assoc]
  rw [hcomm]
  group

end CyclicCoordinates

end Tahara
