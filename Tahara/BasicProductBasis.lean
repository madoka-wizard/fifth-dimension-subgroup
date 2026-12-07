import Tahara.OrderedExpansion
import Tahara.WeightedIdentities

namespace Tahara

open scoped BigOperators

theorem single_finOrderedProduct {G : Type*} [Group G] :
    ∀ {n : ℕ} (g : Fin n → G),
      MonoidAlgebra.single (finOrderedProduct g) (1 : ℤ) =
        finOrderedProduct (fun i => MonoidAlgebra.single (g i) (1 : ℤ)) := by
  intro n
  induction n with
  | zero =>
      intro g
      simp [finOrderedProduct, MonoidAlgebra.one_def]
  | succ n ih =>
      intro g
      rw [finOrderedProduct, finOrderedProduct]
      rw [← ih (fun i => g i.succ)]
      simp

theorem one_add_delta_eq_single {G : Type*} [Group G] (g : G) :
    (1 : ZG G) + delta G g = MonoidAlgebra.single g 1 := by
  simp [delta, MonoidAlgebra.one_def]

theorem orderedPowerWord_zero {G ι : Type*} [Fintype ι] [LinearOrder ι]
    (g : ι → G) : orderedPowerWord g (fun _ => 0) = [] := by
  unfold orderedPowerWord
  generalize (Finset.univ : Finset ι).sort (fun x y => x ≤ y) = l
  induction l with
  | nil => rfl
  | cons i l ih => simp

theorem mul_two_sums {R A B : Type*} [Ring R]
    [Fintype A] [Fintype B]
    (ca : A → ℤ) (cb : B → ℤ) (fa : A → R) (fb : B → R) :
    (∑ a, ca a • fa a) * (∑ b, cb b • fb b) =
      ∑ p : A × B, (ca p.1 * cb p.2) • (fa p.1 * fb p.2) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, mul_zsmul_mul_zsmul]
  rw [Fintype.sum_prod_type]

theorem mul_four_sums {R A B C D : Type*} [Ring R]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ca : A → ℤ) (cb : B → ℤ) (cc : C → ℤ) (cd : D → ℤ)
    (fa : A → R) (fb : B → R) (fc : C → R) (fd : D → R) :
    (∑ a, ca a • fa a) * (∑ b, cb b • fb b) *
        (∑ c, cc c • fc c) * (∑ d, cd d • fd d) =
      ∑ p : A × B × C × D,
        (ca p.1 * cb p.2.1 * cc p.2.2.1 * cd p.2.2.2) •
          (fa p.1 * fb p.2.1 * fc p.2.2.1 * fd p.2.2.2) := by
  rw [mul_assoc, mul_assoc]
  rw [mul_two_sums cc cd fc fd]
  rw [mul_two_sums cb
    (fun p : C × D => cc p.1 * cd p.2) fb
    (fun p : C × D => fc p.1 * fd p.2)]
  rw [mul_two_sums ca
    (fun p : B × C × D => cb p.1 * (cc p.2.1 * cd p.2.2)) fa
    (fun p : B × C × D => fb p.1 * (fc p.2.1 * fd p.2.2))]
  apply Finset.sum_congr rfl
  intro p _
  simp [mul_assoc]

theorem sum_four_products {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (fa : A → ℤ) (fb : B → ℤ) (fc : C → ℤ) (fd : D → ℤ) :
    (∑ a, fa a) * (∑ b, fb b) * (∑ c, fc c) * (∑ d, fd d) =
      ∑ p : A × B × C × D,
        fa p.1 * fb p.2.1 * fc p.2.2.1 * fd p.2.2.2 := by
  simpa using mul_four_sums fa fb fc fd
    (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ))
    (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ))

namespace CyclicCoordinates

universe u
variable {G : Type u} [Group G]
variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

/-- The constant basic product `1`, represented by zero in every bounded
coordinate. -/
def zeroBasicExponent : BasicExponent C D where
  xExp i := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (C.d_ge_two i)⟩
  yExp k := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (C.e_ge_two k)⟩
  zExp l := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (C.f_ge_two l)⟩
  centralExp m :=
    ⟨0, lt_trans Nat.zero_lt_one (D.modulus_gt_one m)⟩

@[simp]
theorem zeroBasicExponent_xExp (i : Fin C.s) :
    ((zeroBasicExponent C D).xExp i).val = 0 := rfl

@[simp]
theorem zeroBasicExponent_yExp (k : Fin C.t) :
    ((zeroBasicExponent C D).yExp k).val = 0 := rfl

@[simp]
theorem zeroBasicExponent_zExp (l : Fin C.r) :
    ((zeroBasicExponent C D).zExp l).val = 0 := rfl

@[simp]
theorem zeroBasicExponent_centralExp (m : Fin D.q) :
    ((zeroBasicExponent C D).centralExp m).val = 0 := rfl

noncomputable def groupBasisElement (a : BasicExponent C D) : ZG G :=
  MonoidAlgebra.single (basicGroupWord C D a) 1

theorem groupBasisElement_eq_blocks (a : BasicExponent C D) :
    groupBasisElement C D a =
      finOrderedProduct (fun i => (1 + delta G (C.x i)) ^ (a.xExp i).val) *
      finOrderedProduct (fun k => (1 + delta G (C.y k)) ^ (a.yExp k).val) *
      finOrderedProduct (fun l => (1 + delta G (C.z l)) ^ (a.zExp l).val) *
      finOrderedProduct (fun m =>
        (1 + delta G (D.generator m : G)) ^ (a.centralExp m).val) := by
  simp_rw [one_add_delta_eq_single, MonoidAlgebra.single_pow, one_pow]
  rw [← single_finOrderedProduct, ← single_finOrderedProduct,
    ← single_finOrderedProduct, ← single_finOrderedProduct]
  simp only [groupBasisElement, basicGroupWord, xWord, yWord, zWord,
    ← finOrderedProduct_eq_orderedProduct]
  simp

theorem basicProduct_eq_finBlocks (a : BasicExponent C D) :
    basicProduct C D a =
      finOrderedProduct (fun i => delta G (C.x i) ^ (a.xExp i).val) *
      finOrderedProduct (fun k => delta G (C.y k) ^ (a.yExp k).val) *
      finOrderedProduct (fun l => delta G (C.z l) ^ (a.zExp l).val) *
      finOrderedProduct (fun m =>
        delta G (D.generator m : G) ^ (a.centralExp m).val) := by
  rw [basicProduct_eq_ordered_blocks]
  simp_rw [← finOrderedProduct_eq_orderedProduct]

/-- The filtration degree of a basic product is its lower-central weight,
not merely its number of displayed difference factors. -/
theorem basicProduct_mem_weighted_AugPow (a : BasicExponent C D) :
    basicProduct C D a ∈ AugPow G (basicWeight C D a) := by
  rw [basicProduct_eq_finBlocks]
  have hx :
      finOrderedProduct (fun i => delta G (C.x i) ^ (a.xExp i).val) ∈
        AugPow G (∑ i, (a.xExp i).val) := by
    apply finOrderedProduct_mem_AugPow
    intro i
    simpa using pow_mem_AugPow G (delta_mem_AugPow_one G (C.x i)) (a.xExp i).val
  have hy :
      finOrderedProduct (fun k => delta G (C.y k) ^ (a.yExp k).val) ∈
        AugPow G (∑ k, 2 * (a.yExp k).val) := by
    apply finOrderedProduct_mem_AugPow
    intro k
    have hk : delta G (C.y k) ∈ AugPow G 2 :=
      delta_gamma_mem 2 (C.y_mem k)
    exact pow_mem_AugPow G hk (a.yExp k).val
  have hz :
      finOrderedProduct (fun l => delta G (C.z l) ^ (a.zExp l).val) ∈
        AugPow G (∑ l, 3 * (a.zExp l).val) := by
    apply finOrderedProduct_mem_AugPow
    intro l
    have hl : delta G (C.z l) ∈ AugPow G 3 :=
      delta_gamma_mem 3 (C.z_mem l)
    exact pow_mem_AugPow G hl (a.zExp l).val
  have hc :
      finOrderedProduct (fun m =>
        delta G (D.generator m : G) ^ (a.centralExp m).val) ∈
        AugPow G (∑ m, 4 * (a.centralExp m).val) := by
    apply finOrderedProduct_mem_AugPow
    intro m
    have hm : delta G (D.generator m : G) ∈ AugPow G 4 :=
      delta_gamma_mem 4 (D.generator m).2
    exact pow_mem_AugPow G hm (a.centralExp m).val
  have hxy := mul_mem_AugPow_all G hx hy
  have hxyz := mul_mem_AugPow_all G hxy hz
  have hxyzc := mul_mem_AugPow_all G hxyz hc
  simpa only [basicWeight, Finset.mul_sum, mul_assoc] using hxyzc

theorem basicProduct_mem_AugPow_three_of_weight (a : BasicExponent C D)
    (ha : 3 ≤ basicWeight C D a) :
    basicProduct C D a ∈ AugPow G 3 :=
  AugPow_antitone_of_pos G (by decide) ha (basicProduct_mem_weighted_AugPow C D a)

/-- E1, first family: a full weight-one power of exponent at least three
belongs to `I³`. -/
theorem x_full_power_mem_AugPow_three (i : Fin C.s) (hi : 3 ≤ C.d i) :
    delta G (C.x i) ^ C.d i ∈ AugPow G 3 := by
  have hpow := pow_mem_AugPow G (delta_mem_AugPow_one G (C.x i)) (C.d i)
  exact AugPow_antitone_of_pos G (by decide) (by simpa using hi) hpow

/-- E1, second family: every retained full power of a weight-two generator
belongs to `I³` (in fact to degree at least four). -/
theorem y_full_power_mem_AugPow_three (k : Fin C.t) :
    delta G (C.y k) ^ C.e k ∈ AugPow G 3 := by
  have hy : delta G (C.y k) ∈ AugPow G 2 :=
    delta_gamma_mem 2 (C.y_mem k)
  have hpow := pow_mem_AugPow G hy (C.e k)
  have hdegree : 3 ≤ 2 * C.e k := by
    have := C.e_ge_two k
    omega
  exact AugPow_antitone_of_pos G (by decide) hdegree hpow

/-- Product of the four Pascal coefficients attached to a bounded normal
form. -/
def basicPascalCoeff (upper lower : BasicExponent C D) : ℤ :=
  pascalCoeff C.d upper.xExp lower.xExp *
  pascalCoeff C.e upper.yExp lower.yExp *
  pascalCoeff C.f upper.zExp lower.zExp *
  pascalCoeff D.modulus upper.centralExp lower.centralExp

/-- Product of the four signed inverse Pascal coefficients. -/
def basicPascalInverseCoeff (upper lower : BasicExponent C D) : ℤ :=
  pascalInverseCoeff C.d upper.xExp lower.xExp *
  pascalInverseCoeff C.e upper.yExp lower.yExp *
  pascalInverseCoeff C.f upper.zExp lower.zExp *
  pascalInverseCoeff D.modulus upper.centralExp lower.centralExp

theorem basicPascal_inverse_reverse (p q : BasicExponent C D) :
    (∑ a : BasicExponent C D,
        basicPascalInverseCoeff C D q a * basicPascalCoeff C D a p) =
      if p = q then 1 else 0 := by
  classical
  rw [← (fullyBoundedProductEquiv C D).sum_comp]
  simp only [fullyBoundedProductEquiv, basicPascalInverseCoeff,
    basicPascalCoeff]
  simp only [Equiv.coe_fn_mk]
  conv_lhs =>
    enter [2, a]
    rw [show
      (pascalInverseCoeff C.d q.xExp a.1 *
          pascalInverseCoeff C.e q.yExp a.2.1 *
          pascalInverseCoeff C.f q.zExp a.2.2.1 *
          pascalInverseCoeff D.modulus q.centralExp a.2.2.2) *
        (pascalCoeff C.d a.1 p.xExp * pascalCoeff C.e a.2.1 p.yExp *
          pascalCoeff C.f a.2.2.1 p.zExp *
          pascalCoeff D.modulus a.2.2.2 p.centralExp) =
        (pascalInverseCoeff C.d q.xExp a.1 * pascalCoeff C.d a.1 p.xExp) *
        (pascalInverseCoeff C.e q.yExp a.2.1 * pascalCoeff C.e a.2.1 p.yExp) *
        (pascalInverseCoeff C.f q.zExp a.2.2.1 * pascalCoeff C.f a.2.2.1 p.zExp) *
        (pascalInverseCoeff D.modulus q.centralExp a.2.2.2 *
          pascalCoeff D.modulus a.2.2.2 p.centralExp) by ring]
  rw [← sum_four_products
    (fun a => pascalInverseCoeff C.d q.xExp a * pascalCoeff C.d a p.xExp)
    (fun a => pascalInverseCoeff C.e q.yExp a * pascalCoeff C.e a p.yExp)
    (fun a => pascalInverseCoeff C.f q.zExp a * pascalCoeff C.f a p.zExp)
    (fun a => pascalInverseCoeff D.modulus q.centralExp a *
      pascalCoeff D.modulus a p.centralExp)]
  rw [pascal_box_inverse_reverse C.d p.xExp q.xExp]
  rw [pascal_box_inverse_reverse C.e p.yExp q.yExp]
  rw [pascal_box_inverse_reverse C.f p.zExp q.zExp]
  rw [pascal_box_inverse_reverse D.modulus p.centralExp q.centralExp]
  by_cases hpq : p = q
  · subst q
    simp
  · rw [if_neg hpq]
    have hfield :
        p.xExp ≠ q.xExp ∨ p.yExp ≠ q.yExp ∨ p.zExp ≠ q.zExp ∨
          p.centralExp ≠ q.centralExp := by
      by_contra h
      push_neg at h
      exact hpq (FullyBoundedCoordinates.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
    rcases hfield with hx | hy | hz | hc
    · simp [hx]
    · simp [hy]
    · simp [hz]
    · simp [hc]

theorem groupBasisElement_expand (a : BasicExponent C D) :
    groupBasisElement C D a =
      ∑ b : BasicExponent C D,
        basicPascalCoeff C D a b • basicProduct C D b := by
  rw [groupBasisElement_eq_blocks]
  rw [finOrderedProduct_one_add_pow C.d (fun i => delta G (C.x i)) a.xExp]
  rw [finOrderedProduct_one_add_pow C.e (fun k => delta G (C.y k)) a.yExp]
  rw [finOrderedProduct_one_add_pow C.f (fun l => delta G (C.z l)) a.zExp]
  rw [finOrderedProduct_one_add_pow D.modulus
    (fun m => delta G (D.generator m : G)) a.centralExp]
  rw [mul_four_sums]
  apply Fintype.sum_equiv (fullyBoundedProductEquiv C D)
  intro p
  simp [fullyBoundedProductEquiv, basicPascalCoeff, basicProduct_eq_finBlocks]

theorem basicProduct_expand (a : BasicExponent C D) :
    basicProduct C D a =
      ∑ b : BasicExponent C D,
        basicPascalInverseCoeff C D a b • groupBasisElement C D b := by
  rw [basicProduct_eq_finBlocks]
  rw [finOrderedProduct_pow_one_add C.d (fun i => delta G (C.x i)) a.xExp]
  rw [finOrderedProduct_pow_one_add C.e (fun k => delta G (C.y k)) a.yExp]
  rw [finOrderedProduct_pow_one_add C.f (fun l => delta G (C.z l)) a.zExp]
  rw [finOrderedProduct_pow_one_add D.modulus
    (fun m => delta G (D.generator m : G)) a.centralExp]
  rw [mul_four_sums]
  apply Fintype.sum_equiv (fullyBoundedProductEquiv C D)
  intro p
  simp [fullyBoundedProductEquiv, basicPascalInverseCoeff,
    groupBasisElement_eq_blocks]

/-- The ordinary group-element basis, reindexed by bounded normal forms. -/
noncomputable def standardGroupBasis :
    Module.Basis (BasicExponent C D) ℤ (ZG G) :=
  (Finsupp.basisSingleOne : Module.Basis G ℤ (ZG G)).reindex
    (basicGroupWordEquiv C D).symm

@[simp]
theorem standardGroupBasis_apply (a : BasicExponent C D) :
    standardGroupBasis C D a = groupBasisElement C D a := by
  calc
    standardGroupBasis C D a =
        (Finsupp.basisSingleOne : Module.Basis G ℤ (ZG G))
          (basicGroupWordEquiv C D a) := by
      exact Module.Basis.reindex_apply
        (Finsupp.basisSingleOne : Module.Basis G ℤ (ZG G))
        (basicGroupWordEquiv C D).symm a
    _ = groupBasisElement C D a := by rfl

/-- The linear change of generators sending the standard group basis to the
basic products. -/
noncomputable def basicProductLinearMap : ZG G →ₗ[ℤ] ZG G :=
  (standardGroupBasis C D).constr ℤ (basicProduct C D)

@[simp]
theorem basicProductLinearMap_apply_basis (a : BasicExponent C D) :
    basicProductLinearMap C D (groupBasisElement C D a) = basicProduct C D a := by
  rw [← standardGroupBasis_apply]
  exact Module.Basis.constr_basis (standardGroupBasis C D) ℤ (basicProduct C D) a

/-- The candidate inverse Pascal transform, defined on the standard group
basis. -/
noncomputable def basicProductInverseLinearMap : ZG G →ₗ[ℤ] ZG G :=
  (standardGroupBasis C D).constr ℤ fun a =>
    ∑ b : BasicExponent C D,
      basicPascalCoeff C D a b • groupBasisElement C D b

@[simp]
theorem basicProductInverseLinearMap_apply_basis (a : BasicExponent C D) :
    basicProductInverseLinearMap C D (groupBasisElement C D a) =
      ∑ b : BasicExponent C D,
        basicPascalCoeff C D a b • groupBasisElement C D b := by
  rw [← standardGroupBasis_apply]
  exact Module.Basis.constr_basis (standardGroupBasis C D) ℤ _ a

theorem basicProductLinearMap_comp_inverse :
    (basicProductLinearMap C D).comp (basicProductInverseLinearMap C D) =
      LinearMap.id := by
  apply (standardGroupBasis C D).ext
  intro a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, standardGroupBasis_apply,
    basicProductInverseLinearMap_apply_basis, map_sum, map_zsmul,
    basicProductLinearMap_apply_basis]
  exact (groupBasisElement_expand C D a).symm

theorem basicProductInverseLinearMap_apply_product (a : BasicExponent C D) :
    basicProductInverseLinearMap C D (basicProduct C D a) =
      groupBasisElement C D a := by
  rw [basicProduct_expand]
  simp only [map_sum, map_zsmul, basicProductInverseLinearMap_apply_basis]
  apply (standardGroupBasis C D).repr.injective
  simp_rw [← standardGroupBasis_apply C D]
  ext c
  simp only [map_sum, map_zsmul, Module.Basis.repr_self]
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [basicPascal_inverse_reverse]
  by_cases h : a = c
  · subst c
    simp
  · have hc : c ≠ a := fun hca => h hca.symm
    simp [h, hc]

theorem basicProductInverse_comp_linearMap :
    (basicProductInverseLinearMap C D).comp (basicProductLinearMap C D) =
      LinearMap.id := by
  apply (standardGroupBasis C D).ext
  intro a
  simp [standardGroupBasis_apply, basicProductInverseLinearMap_apply_product]

/-- The integral automorphism taking the standard group basis to the basic
product family. -/
noncomputable def basicProductLinearEquiv : ZG G ≃ₗ[ℤ] ZG G :=
  LinearEquiv.ofLinear (basicProductLinearMap C D)
    (basicProductInverseLinearMap C D)
    (basicProductLinearMap_comp_inverse C D)
    (basicProductInverse_comp_linearMap C D)

/-- D6--D7: all bounded basic products form an actual integral basis of the
whole group ring. -/
noncomputable def basicProductBasis :
    Module.Basis (BasicExponent C D) ℤ (ZG G) :=
  (standardGroupBasis C D).map (basicProductLinearEquiv C D)

@[simp]
theorem basicProductBasis_apply (a : BasicExponent C D) :
    basicProductBasis C D a = basicProduct C D a := by
  simp [basicProductBasis, basicProductLinearEquiv,
    basicProductLinearMap_apply_basis]

theorem basicProductBasis_repr_basicProduct
    (a b : BasicExponent C D) :
    (basicProductBasis C D).repr (basicProduct C D a) b =
      if b = a then 1 else 0 := by
  rw [← basicProductBasis_apply C D a]
  have h := congrArg (fun f : BasicExponent C D →₀ ℤ => f b)
    ((basicProductBasis C D).repr_self a)
  simpa [Finsupp.single_apply, eq_comm] using h

theorem basicProductBasis_repr_groupBasisElement
    (a b : BasicExponent C D) :
    (basicProductBasis C D).repr (groupBasisElement C D a) b =
      basicPascalCoeff C D a b := by
  rw [groupBasisElement_expand]
  simp_rw [← basicProductBasis_apply C D]
  simp only [map_sum, map_zsmul, Module.Basis.repr_self,
    Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  simp

@[simp]
theorem basicLength_zeroBasicExponent :
    basicLength C D (zeroBasicExponent C D) = 0 := by
  simp [basicLength]

theorem basicLength_eq_zero_iff (a : BasicExponent C D) :
    basicLength C D a = 0 ↔ a = zeroBasicExponent C D := by
  constructor
  · intro h
    simp only [basicLength] at h
    have hx : ∑ i, (a.xExp i).val = 0 := by omega
    have hy : ∑ k, (a.yExp k).val = 0 := by omega
    have hz : ∑ l, (a.zExp l).val = 0 := by omega
    have hc : ∑ m, (a.centralExp m).val = 0 := by omega
    apply FullyBoundedCoordinates.ext
    · funext i
      apply Fin.ext
      simpa using congrFun
        ((Fintype.sum_eq_zero_iff_of_nonneg (fun _ => Nat.zero_le _)).mp hx) i
    · funext k
      apply Fin.ext
      simpa using congrFun
        ((Fintype.sum_eq_zero_iff_of_nonneg (fun _ => Nat.zero_le _)).mp hy) k
    · funext l
      apply Fin.ext
      simpa using congrFun
        ((Fintype.sum_eq_zero_iff_of_nonneg (fun _ => Nat.zero_le _)).mp hz) l
    · funext m
      apply Fin.ext
      simpa using congrFun
        ((Fintype.sum_eq_zero_iff_of_nonneg (fun _ => Nat.zero_le _)).mp hc) m
  · rintro rfl
    exact basicLength_zeroBasicExponent C D

@[simp]
theorem basicProduct_zeroBasicExponent :
    basicProduct C D (zeroBasicExponent C D) = 1 := by
  simp [basicProduct, basicDeltaWord, orderedPowerWord_zero, deltaWord]

theorem basicProductBasis_repr_one (a : BasicExponent C D) :
    (basicProductBasis C D).repr (1 : ZG G) a =
      if a = zeroBasicExponent C D then 1 else 0 := by
  calc
    (basicProductBasis C D).repr (1 : ZG G) a =
        (basicProductBasis C D).repr
          (basicProduct C D (zeroBasicExponent C D)) a := by
            rw [basicProduct_zeroBasicExponent]
    _ = (basicProductBasis C D).repr
          (basicProductBasis C D (zeroBasicExponent C D)) a := by
            rw [basicProductBasis_apply]
    _ = (Finsupp.single (zeroBasicExponent C D) 1) a := by
      exact congrArg (fun f : BasicExponent C D →₀ ℤ => f a)
        ((basicProductBasis C D).repr_self (zeroBasicExponent C D))
    _ = if a = zeroBasicExponent C D then 1 else 0 := by
      simp [Finsupp.single_apply, eq_comm]

theorem augmentation_basicProduct (a : BasicExponent C D) :
    augmentation G (basicProduct C D a) =
      if a = zeroBasicExponent C D then 1 else 0 := by
  by_cases ha : a = zeroBasicExponent C D
  · subst a
    simp
  · rw [if_neg ha]
    have hlen : basicLength C D a ≠ 0 := fun hzero =>
      ha ((basicLength_eq_zero_iff C D a).mp hzero)
    have hmem := basicProduct_mem_AugPow C D a hlen
    have hpos : 1 ≤ basicLength C D a := Nat.one_le_iff_ne_zero.mpr hlen
    have hmem1 : basicProduct C D a ∈ AugPow G 1 :=
      AugPow_antitone_of_pos G (by decide) hpos hmem
    rw [AugPow_one_eq_ker_augmentation] at hmem1
    exact hmem1

/-- D7: in the basic-product basis, augmentation is exactly the coefficient
of the zero exponent, i.e. of the basis vector `1`. -/
theorem augmentation_eq_basicProductBasis_repr_zero (x : ZG G) :
    augmentation G x =
      (basicProductBasis C D).repr x (zeroBasicExponent C D) := by
  conv_lhs => rw [← (basicProductBasis C D).sum_repr x]
  simp only [map_sum, map_zsmul, basicProductBasis_apply,
    augmentation_basicProduct, smul_eq_mul]
  simp

theorem mem_AugPow_one_iff_basicProductBasis_repr_zero (x : ZG G) :
    x ∈ AugPow G 1 ↔
      (basicProductBasis C D).repr x (zeroBasicExponent C D) = 0 := by
  rw [AugPow_one_eq_ker_augmentation, LinearMap.mem_ker,
    augmentation_eq_basicProductBasis_repr_zero]

/-- The index set obtained by deleting the constant basic product. -/
abbrev NonzeroBasicExponent :=
  {a : BasicExponent C D // a ≠ zeroBasicExponent C D}

/-- A nonconstant basic product, regarded as an element of the augmentation
ideal. -/
noncomputable def nonzeroBasicProduct (a : NonzeroBasicExponent C D) :
    AugPow G 1 := by
  refine ⟨basicProduct C D a.1, ?_⟩
  rw [AugPow_one_eq_ker_augmentation, LinearMap.mem_ker,
    augmentation_basicProduct]
  simp [a.2]

@[simp]
theorem coe_nonzeroBasicProduct (a : NonzeroBasicExponent C D) :
    (nonzeroBasicProduct C D a : ZG G) = basicProduct C D a.1 :=
  rfl

theorem nonzeroBasicProduct_linearIndependent :
    LinearIndependent ℤ (nonzeroBasicProduct C D) := by
  apply LinearIndependent.of_comp (AugPow G 1).subtype
  simpa [Function.comp_def, basicProductBasis_apply] using
    (basicProductBasis C D).linearIndependent.comp
      (fun a : NonzeroBasicExponent C D => a.1) Subtype.val_injective

theorem nonzeroBasicProduct_span_top :
    (⊤ : Submodule ℤ (AugPow G 1)) ≤
      Submodule.span ℤ (Set.range (nonzeroBasicProduct C D)) := by
  intro x _hx
  let b := basicProductBasis C D
  have hzero : b.repr (x : ZG G) (zeroBasicExponent C D) = 0 :=
    (mem_AugPow_one_iff_basicProductBasis_repr_zero C D (x : ZG G)).mp x.2
  have hsum := b.sum_repr (x : ZG G)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (zeroBasicExponent C D)] at hsum
  rw [hzero, zero_smul, zero_add] at hsum
  have hsumSub :
      (∑ a : NonzeroBasicExponent C D,
          b.repr (x : ZG G) a.1 • nonzeroBasicProduct C D a) = x := by
    apply Subtype.ext
    simpa [b, basicProductBasis_apply] using hsum
  rw [← hsumSub]
  apply Submodule.sum_mem
  intro a _ha
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_range_self a)

/-- The precise D7 basis statement: the nonconstant basic products form an
integral basis of the augmentation ideal. -/
noncomputable def augmentationIdealBasicProductBasis :
    Module.Basis (NonzeroBasicExponent C D) ℤ (AugPow G 1) :=
  Module.Basis.mk (nonzeroBasicProduct_linearIndependent C D)
    (nonzeroBasicProduct_span_top C D)

@[simp]
theorem augmentationIdealBasicProductBasis_apply
    (a : NonzeroBasicExponent C D) :
    augmentationIdealBasicProductBasis C D a = nonzeroBasicProduct C D a := by
  exact congrFun (Module.Basis.coe_mk _ _) a

end CyclicCoordinates

end Tahara
