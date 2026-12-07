import Tahara.Phi

/-! Construction of the coordinate map `Phi : E → I³/I⁵`. -/

namespace Tahara

variable {G : Type*} [Group G]

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

/-- Put a proved element of `I³` into the quotient `I³/I⁵`. -/
noncomputable def quotient35Of (z : ZG G) (hz : z ∈ AugPow G 3) :
    AugQuotient35 G :=
  (I5InI3 G).mkQ ⟨z, hz⟩

theorem quotient35Of_eq_zero_of_mem_five
    (z : ZG G) (hz3 : z ∈ AugPow G 3) (hz5 : z ∈ AugPow G 5) :
    quotient35Of (G := G) z hz3 = 0 := by
  change (Submodule.Quotient.mk ⟨z, hz3⟩ : AugQuotient35 G) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact hz5

noncomputable def cubicImage (q : WeakTriple C.s) : AugQuotient35 G :=
  quotient35Of
    (delta G (C.x q.i) * delta G (C.x q.j) * delta G (C.x q.k)) (by
      have hi := delta_mem_AugPow_one G (C.x q.i)
      have hj := delta_mem_AugPow_one G (C.x q.j)
      have hk := delta_mem_AugPow_one G (C.x q.k)
      simpa [mul_assoc] using mul_mem_AugPow_all G (mul_mem_AugPow_all G hi hj) hk)

noncomputable def mixedImage (i : Fin C.s) (k : Fin C.t) :
    AugQuotient35 G :=
  quotient35Of (delta G (C.x i) * delta G (C.y k))
    (mul_mem_AugPow_all G (delta_mem_AugPow_one G (C.x i))
      (delta_gamma_mem 2 (C.y_mem k)))

noncomputable def freeZImage (l : Fin C.r) : AugQuotient35 G :=
  quotient35Of (delta G (C.z l)) (delta_gamma_mem 3 (C.z_mem l))

noncomputable def quarticImage (q : WeakQuadruple C.s) :
    AugQuotient35 G :=
  quotient35Of
    (delta G (C.x q.i) * delta G (C.x q.j) *
      delta G (C.x q.k) * delta G (C.x q.l)) (by
      have hi := delta_mem_AugPow_one G (C.x q.i)
      have hj := delta_mem_AugPow_one G (C.x q.j)
      have hk := delta_mem_AugPow_one G (C.x q.k)
      have hl := delta_mem_AugPow_one G (C.x q.l)
      have h4 :
          delta G (C.x q.i) * delta G (C.x q.j) *
              delta G (C.x q.k) * delta G (C.x q.l) ∈ AugPow G 4 := by
        simpa [mul_assoc] using mul_mem_AugPow_all G
          (mul_mem_AugPow_all G (mul_mem_AugPow_all G hi hj) hk) hl
      exact AugPow_antitone_of_pos G (by omega) (by omega) h4)

noncomputable def xxyImage (p : WeakPair C.s) (k : Fin C.t) :
    AugQuotient35 G :=
  quotient35Of
    (delta G (C.x p.i) * delta G (C.x p.j) * delta G (C.y k)) (by
      have hi := delta_mem_AugPow_one G (C.x p.i)
      have hj := delta_mem_AugPow_one G (C.x p.j)
      have hk := delta_gamma_mem 2 (C.y_mem k)
      have h4 :
          delta G (C.x p.i) * delta G (C.x p.j) * delta G (C.y k) ∈
            AugPow G 4 := by
        simpa [mul_assoc] using mul_mem_AugPow_all G (mul_mem_AugPow_all G hi hj) hk
      exact AugPow_antitone_of_pos G (by omega) (by omega) h4)

noncomputable def xzImage (i : Fin C.s) (l : Fin C.r) :
    AugQuotient35 G :=
  quotient35Of (delta G (C.x i) * delta G (C.z l)) (by
    have h4 := mul_mem_AugPow_all G (delta_mem_AugPow_one G (C.x i))
      (delta_gamma_mem 3 (C.z_mem l))
    exact AugPow_antitone_of_pos G (by omega) (by omega) h4)

noncomputable def yyImage (p : WeakPair C.t) : AugQuotient35 G :=
  quotient35Of (delta G (C.y p.i) * delta G (C.y p.j)) (by
    have h4 := mul_mem_AugPow_all G (delta_gamma_mem 2 (C.y_mem p.i))
      (delta_gamma_mem 2 (C.y_mem p.j))
    exact AugPow_antitone_of_pos G (by omega) (by omega) h4)

/-- G6: the central coordinate assignment is additive modulo `I⁵`. -/
noncomputable def centralImageHom :
    Additive (gamma G 4) →+ AugQuotient35 G where
  toFun h := quotient35Of (delta G (h.toMul : G))
    (AugPow_antitone_of_pos G (by omega) (by omega)
      (delta_gamma_mem 4 h.toMul.2))
  map_zero' := by
    change (Submodule.Quotient.mk ⟨delta G 1, _⟩ : AugQuotient35 G) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change delta G 1 ∈ AugPow G 5
    simp
  map_add' h h' := by
    change (I5InI3 G).mkQ ⟨delta G ((h.toMul : G) * h'.toMul), _⟩ =
      (I5InI3 G).mkQ ⟨delta G (h.toMul : G), _⟩ +
        (I5InI3 G).mkQ ⟨delta G (h'.toMul : G), _⟩
    rw [← LinearMap.map_add, I5InI3_mkQ_eq_iff]
    change delta G ((h.toMul : G) * h'.toMul) -
      (delta G (h.toMul : G) + delta G (h'.toMul : G)) ∈ AugPow G 5
    have hh : delta G (h.toMul : G) ∈ AugPow G 4 := delta_gamma_mem 4 h.toMul.2
    have hh' : delta G (h'.toMul : G) ∈ AugPow G 4 := delta_gamma_mem 4 h'.toMul.2
    have h8 : delta G (h.toMul : G) * delta G (h'.toMul : G) ∈
        AugPow G 8 := by simpa using mul_mem_AugPow_all G hh hh'
    have h5 := AugPow_antitone_of_pos G (by decide : 1 ≤ 5)
      (by decide : 5 ≤ 8) h8
    rw [delta_mul]
    simpa only [add_sub_cancel_left] using h5

@[simp]
theorem centralImageHom_apply (h : gamma G 4) :
    centralImageHom (G := G) (Additive.ofMul h) =
      quotient35Of (delta G (h : G))
        (AugPow_antitone_of_pos G (by omega) (by omega)
          (delta_gamma_mem 4 h.2)) := by
  rfl

/-- Convert the cyclic coordinates of the fourth layer back to the actual
group `γ₄`, now in additive notation. -/
noncomputable def centralCoordinatesToGammaFour :
    CentralCoordinates D →+ Additive (gamma G 4) where
  toFun a := Additive.ofMul (D.equiv.symm (fun m => Multiplicative.ofAdd (a m)))
  map_zero' := by
    change D.equiv.symm (fun _ => Multiplicative.ofAdd 0) = 1
    apply D.equiv.injective
    funext m
    simp
  map_add' a b := by
    change D.equiv.symm (fun m => Multiplicative.ofAdd (a m + b m)) =
      D.equiv.symm (fun m => Multiplicative.ofAdd (a m)) *
        D.equiv.symm (fun m => Multiplicative.ofAdd (b m))
    apply D.equiv.injective
    funext m
    simp

@[simp]
theorem centralCoordinatesToGammaFour_of_actual (h : gamma G 4) :
    centralCoordinatesToGammaFour D (CoordinateModule.centralCoordinatesOf D h) =
      Additive.ofMul h := by
  change D.equiv.symm
      (fun m => Multiplicative.ofAdd (Multiplicative.toAdd (D.equiv h m))) = h
  apply D.equiv.injective
  funext m
  simp

noncomputable def centralBlockMap :
    CentralCoordinates D →ₗ[ℤ] AugQuotient35 G :=
  (centralImageHom (G := G)).comp (centralCoordinatesToGammaFour D) |>.toIntLinearMap

theorem central_generator_pow_modulus (m : Fin D.q) :
    D.generator m ^ D.modulus m = 1 := by
  apply D.equiv.injective
  calc
    D.equiv (D.generator m ^ D.modulus m) =
        (D.equiv (D.generator m)) ^ D.modulus m := map_pow _ _ _
    _ = (Pi.mulSingle m (Multiplicative.ofAdd (1 : ZMod (D.modulus m)))) ^
        D.modulus m := by
          rw [GammaFourCoordinates.generator, D.equiv.apply_symm_apply]
    _ = 1 := by
      funext j
      by_cases hj : j = m
      · subst j
        simp only [Pi.pow_apply, Pi.mulSingle_eq_same, Pi.one_apply]
        change Multiplicative.ofAdd (1 : ZMod (D.modulus m)) ^ D.modulus m = 1
        rw [← ofAdd_nsmul]
        simp
      · simp [hj]
    _ = D.equiv 1 := (map_one D.equiv).symm

/-- The universal additive map out of one cyclic coordinate. -/
noncomputable def cyclicLift (n : ℕ) (x : AugQuotient35 G)
    (hx : (n : ℤ) • x = 0) : ZMod n →ₗ[ℤ] AugQuotient35 G :=
  (ZMod.lift n ⟨{
    toFun := fun z => z • x
    map_zero' := zero_smul ℤ x
    map_add' := fun a b => add_smul a b x
  }, hx⟩).toIntLinearMap

@[simp]
theorem cyclicLift_one (n : ℕ) (x : AugQuotient35 G)
    (hx : (n : ℤ) • x = 0) :
    cyclicLift (G := G) n x hx 1 = x := by
  calc
    cyclicLift (G := G) n x hx 1 =
        ZMod.lift n ⟨{
          toFun := fun z => z • x
          map_zero' := zero_smul ℤ x
          map_add' := fun a b => add_smul a b x
        }, hx⟩ (1 : ZMod n) := rfl
    _ = x := by
      rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) by simp, ZMod.lift_coe]
      simp

theorem quarticImage_annihilated (q : WeakQuadruple C.s) :
    (C.d q.i : ℤ) • quarticImage C q = 0 := by
  apply quotient35Of_eq_zero_of_mem_five
  exact d_smul_xxxx_mem_AugPow_five C q.i q.j q.k q.l

theorem xxyImage_annihilated (p : WeakPair C.s) (k : Fin C.t) :
    (Nat.gcd (C.d p.i) (C.e k) : ℤ) • xxyImage C p k = 0 := by
  apply quotient35Of_eq_zero_of_mem_five
  exact gcd_de_smul_xxy_mem_AugPow_five C p.i p.j k

theorem xzImage_annihilated (i : Fin C.s) (l : Fin C.r) :
    (Nat.gcd (C.d i) (C.f l) : ℤ) • xzImage C i l = 0 := by
  apply quotient35Of_eq_zero_of_mem_five
  exact gcd_df_smul_xz_mem_AugPow_five C i l

theorem yyImage_annihilated (p : WeakPair C.t) :
    (C.e p.i : ℤ) • yyImage C p = 0 := by
  apply quotient35Of_eq_zero_of_mem_five
  exact e_smul_yy_mem_AugPow_five C p.i p.j

theorem centralGeneratorImage_annihilated (m : Fin D.q) :
    (D.modulus m : ℤ) •
        centralImageHom (G := G) (Additive.ofMul (D.generator m)) = 0 := by
  rw [← map_zsmul]
  rw [show (D.modulus m : ℤ) • Additive.ofMul (D.generator m) =
      Additive.ofMul (D.generator m ^ D.modulus m) by
    simpa using (Additive.ofMul_pow (D.modulus m) (D.generator m)).symm]
  rw [central_generator_pow_modulus D]
  simp

/-! Small reusable finite-family maps keep the final definition of `Phi`
componentwise and inexpensive to elaborate. -/

noncomputable def freeFamilyMap {I : Type*} [Fintype I]
    (x : I → AugQuotient35 G) : (I → ℤ) →ₗ[ℤ] AugQuotient35 G where
  toFun a := ∑ i, a i • x i
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

noncomputable def freeFamilyMap₂ {I : Type*} [Fintype I]
    {K : I → Type*} [∀ i, Fintype (K i)]
    (x : (i : I) → K i → AugQuotient35 G) :
    ((i : I) → K i → ℤ) →ₗ[ℤ] AugQuotient35 G where
  toFun a := ∑ i, ∑ k, a i k • x i k
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

noncomputable def cyclicFamilyMap {I : Type*} [Fintype I]
    (n : I → ℕ) (x : I → AugQuotient35 G)
    (hx : ∀ i, (n i : ℤ) • x i = 0) :
    ((i : I) → ZMod (n i)) →ₗ[ℤ] AugQuotient35 G where
  toFun a := ∑ i, cyclicLift (G := G) (n i) (x i) (hx i) (a i)
  map_add' a b := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' z a := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

noncomputable def cyclicFamilyMap₂ {I : Type*} [Fintype I]
    {K : I → Type*} [∀ i, Fintype (K i)]
    (n : (i : I) → K i → ℕ)
    (x : (i : I) → (k : K i) → AugQuotient35 G)
    (hx : ∀ i k, (n i k : ℤ) • x i k = 0) :
    ((i : I) → (k : K i) → ZMod (n i k)) →ₗ[ℤ] AugQuotient35 G where
  toFun a := ∑ i, ∑ k, cyclicLift (G := G) (n i k) (x i k) (hx i k) (a i k)
  map_add' a b := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' z a := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

def cubicProjection : CoordinateModule C D →ₗ[ℤ] CubicCoordinates C where
  toFun := CoordinateModule.cubic C D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mixedProjection : CoordinateModule C D →ₗ[ℤ] MixedCoordinates C where
  toFun := CoordinateModule.mixed C D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def freeZProjection : CoordinateModule C D →ₗ[ℤ] FreeZCoordinates C where
  toFun := CoordinateModule.freeZ C D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def quarticProjection : CoordinateModule C D →ₗ[ℤ] QuarticCoordinates C where
  toFun := CoordinateModule.quartic C D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def xxyProjection : CoordinateModule C D →ₗ[ℤ] XXYCoordinates C where
  toFun := CoordinateModule.xxy C D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def xzProjection : CoordinateModule C D →ₗ[ℤ] XZCoordinates C where
  toFun := CoordinateModule.xz C D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def yyProjection : CoordinateModule C D →ₗ[ℤ] YYCoordinates C where
  toFun := CoordinateModule.yy C D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def centralProjection : CoordinateModule C D →ₗ[ℤ] CentralCoordinates D where
  toFun := CoordinateModule.central C D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- G7: the coordinate assignment (13.1), before checking the seven
relations. -/
noncomputable def Phi :
    CoordinateModule C D →ₗ[ℤ] AugQuotient35 G :=
  (freeFamilyMap (G := G) (cubicImage C)).comp (cubicProjection C D) +
  (freeFamilyMap₂ (G := G) (mixedImage C)).comp (mixedProjection C D) +
  (freeFamilyMap (G := G) (freeZImage C)).comp (freeZProjection C D) +
  (cyclicFamilyMap (G := G) (fun q => C.d q.i) (quarticImage C)
    (quarticImage_annihilated C)).comp (quarticProjection C D) +
  (cyclicFamilyMap₂ (G := G) (fun p k => Nat.gcd (C.d p.i) (C.e k))
    (xxyImage C) (xxyImage_annihilated C)).comp (xxyProjection C D) +
  (cyclicFamilyMap₂ (G := G) (fun i l => Nat.gcd (C.d i) (C.f l))
    (xzImage C) (xzImage_annihilated C)).comp (xzProjection C D) +
  (cyclicFamilyMap (G := G) (fun p => C.e p.i) (yyImage C)
    (yyImage_annihilated C)).comp (yyProjection C D) +
  (centralBlockMap D).comp (centralProjection C D)

/-! Evaluation on the coordinate generators.  Keeping these lemmas separate
from the relation proofs prevents large nested products from being unfolded
there. -/

@[simp]
theorem freeFamilyMap_single {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → AugQuotient35 G) (i : I) (z : ℤ) :
    freeFamilyMap (G := G) x (Pi.single i z) = z • x i := by
  simp [freeFamilyMap]

@[simp]
theorem freeFamilyMap₂_single {I : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (x : (i : I) → K i → AugQuotient35 G) (i : I) (k : K i) (z : ℤ) :
    freeFamilyMap₂ (G := G) x (Pi.single i (Pi.single k z)) = z • x i k := by
  classical
  let a : (i' : I) → K i' → ℤ := Pi.single i (Pi.single k z)
  change (∑ i', ∑ k', a i' k' • x i' k') = z • x i k
  rw [Finset.sum_eq_single i]
  · dsimp [a]
    rw [Pi.single_eq_same]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      rw [Pi.single_eq_of_ne hk']
      simp
    · simp
  · intro i' _ hi'
    dsimp [a]
    rw [Pi.single_eq_of_ne hi']
    simp
  · simp

@[simp]
theorem cyclicFamilyMap_single {I : Type*} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (x : I → AugQuotient35 G)
    (hx : ∀ i, (n i : ℤ) • x i = 0) (i : I) :
    cyclicFamilyMap (G := G) n x hx (Pi.single i 1) = x i := by
  classical
  let a : (i' : I) → ZMod (n i') := Pi.single i 1
  change (∑ i', cyclicLift (G := G) (n i') (x i') (hx i') (a i')) = x i
  rw [Finset.sum_eq_single i]
  · rw [show a i = 1 by
      dsimp [a]
      exact Pi.single_eq_same i 1]
    simp
  · intro i' _ hi'
    rw [show a i' = 0 by
      dsimp [a]
      exact Pi.single_eq_of_ne hi' 1]
    simp
  · simp

@[simp]
theorem cyclicFamilyMap₂_single {I : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (n : (i : I) → K i → ℕ)
    (x : (i : I) → K i → AugQuotient35 G)
    (hx : ∀ i k, (n i k : ℤ) • x i k = 0) (i : I) (k : K i) :
    cyclicFamilyMap₂ (G := G) n x hx (Pi.single i (Pi.single k 1)) = x i k := by
  classical
  let a : (i' : I) → (k' : K i') → ZMod (n i' k') :=
    Pi.single i (Pi.single k 1)
  change (∑ i', ∑ k', cyclicLift (G := G) (n i' k') (x i' k') (hx i' k')
    (a i' k')) = x i k
  rw [Finset.sum_eq_single i]
  · dsimp [a]
    rw [Pi.single_eq_same]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      rw [Pi.single_eq_of_ne hk']
      simp
    · simp
  · intro i' _ hi'
    dsimp [a]
    rw [Pi.single_eq_of_ne hi']
    simp
  · simp

@[simp]
theorem Phi_cubicUnit (q : WeakTriple C.s) :
    Phi C D (CoordinateModule.cubicUnit C D q) = cubicImage C q := by
  classical
  simp [Phi, CoordinateModule.cubicUnit, CoordinateModule.mk,
    CoordinateModule.cubic, CoordinateModule.mixed, CoordinateModule.freeZ,
    CoordinateModule.quartic, CoordinateModule.xxy, CoordinateModule.xz,
    CoordinateModule.yy, CoordinateModule.central,
    cubicProjection, mixedProjection, freeZProjection, quarticProjection,
    xxyProjection, xzProjection, yyProjection, centralProjection]

@[simp]
theorem Phi_mixedUnit (i : Fin C.s) (k : Fin C.t) :
    Phi C D (CoordinateModule.mixedUnit C D i k) = mixedImage C i k := by
  classical
  simp [Phi, CoordinateModule.mixedUnit, CoordinateModule.mk,
    CoordinateModule.cubic, CoordinateModule.mixed, CoordinateModule.freeZ,
    CoordinateModule.quartic, CoordinateModule.xxy, CoordinateModule.xz,
    CoordinateModule.yy, CoordinateModule.central,
    cubicProjection, mixedProjection, freeZProjection, quarticProjection,
    xxyProjection, xzProjection, yyProjection, centralProjection]

@[simp]
theorem Phi_freeZUnit (l : Fin C.r) :
    Phi C D (CoordinateModule.freeZUnit C D l) = freeZImage C l := by
  classical
  simp [Phi, CoordinateModule.freeZUnit, CoordinateModule.mk,
    CoordinateModule.cubic, CoordinateModule.mixed, CoordinateModule.freeZ,
    CoordinateModule.quartic, CoordinateModule.xxy, CoordinateModule.xz,
    CoordinateModule.yy, CoordinateModule.central,
    cubicProjection, mixedProjection, freeZProjection, quarticProjection,
    xxyProjection, xzProjection, yyProjection, centralProjection]

@[simp]
theorem Phi_quarticUnit (q : WeakQuadruple C.s) :
    Phi C D (CoordinateModule.quarticUnit C D q) = quarticImage C q := by
  classical
  simp [Phi, CoordinateModule.quarticUnit, CoordinateModule.mk,
    CoordinateModule.cubic, CoordinateModule.mixed, CoordinateModule.freeZ,
    CoordinateModule.quartic, CoordinateModule.xxy, CoordinateModule.xz,
    CoordinateModule.yy, CoordinateModule.central,
    cubicProjection, mixedProjection, freeZProjection, quarticProjection,
    xxyProjection, xzProjection, yyProjection, centralProjection]

@[simp]
theorem Phi_xxyUnit (p : WeakPair C.s) (k : Fin C.t) :
    Phi C D (CoordinateModule.xxyUnit C D p k) = xxyImage C p k := by
  classical
  simp [Phi, CoordinateModule.xxyUnit, CoordinateModule.mk,
    CoordinateModule.cubic, CoordinateModule.mixed, CoordinateModule.freeZ,
    CoordinateModule.quartic, CoordinateModule.xxy, CoordinateModule.xz,
    CoordinateModule.yy, CoordinateModule.central,
    cubicProjection, mixedProjection, freeZProjection, quarticProjection,
    xxyProjection, xzProjection, yyProjection, centralProjection]

@[simp]
theorem Phi_xzUnit (i : Fin C.s) (l : Fin C.r) :
    Phi C D (CoordinateModule.xzUnit C D i l) = xzImage C i l := by
  classical
  simp [Phi, CoordinateModule.xzUnit, CoordinateModule.mk,
    CoordinateModule.cubic, CoordinateModule.mixed, CoordinateModule.freeZ,
    CoordinateModule.quartic, CoordinateModule.xxy, CoordinateModule.xz,
    CoordinateModule.yy, CoordinateModule.central,
    cubicProjection, mixedProjection, freeZProjection, quarticProjection,
    xxyProjection, xzProjection, yyProjection, centralProjection]

@[simp]
theorem Phi_yyUnit (p : WeakPair C.t) :
    Phi C D (CoordinateModule.yyUnit C D p) = yyImage C p := by
  classical
  simp [Phi, CoordinateModule.yyUnit, CoordinateModule.mk,
    CoordinateModule.cubic, CoordinateModule.mixed, CoordinateModule.freeZ,
    CoordinateModule.quartic, CoordinateModule.xxy, CoordinateModule.xz,
    CoordinateModule.yy, CoordinateModule.central,
    cubicProjection, mixedProjection, freeZProjection, quarticProjection,
    xxyProjection, xzProjection, yyProjection, centralProjection]

@[simp]
theorem Phi_centralElement (h : gamma G 4) :
    Phi C D (CoordinateModule.centralElement C D h) =
      centralImageHom (G := G) (Additive.ofMul h) := by
  classical
  simp [Phi, CoordinateModule.centralElement, CoordinateModule.mk,
    CoordinateModule.cubic, CoordinateModule.mixed, CoordinateModule.freeZ,
    CoordinateModule.quartic, CoordinateModule.xxy, CoordinateModule.xz,
    CoordinateModule.yy, CoordinateModule.central,
    cubicProjection, mixedProjection, freeZProjection, quarticProjection,
    xxyProjection, xzProjection, yyProjection, centralProjection,
    centralBlockMap]

end CyclicCoordinates

end Tahara
