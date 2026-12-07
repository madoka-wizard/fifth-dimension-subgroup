import Tahara.CentralCoordinates

/-!
# Basic ordered products

This file fixes the concrete weight-increasing word

`X_1,...,X_s,Y_1,...,Y_t,Z_1,...,Z_r,A_1,...,A_q`

where `A_m = zeta_m - 1` comes from the derived cyclic coordinates on
`gamma G 4`.  It proves D1 in this order and realizes every basic product as
one literal `deltaWord`; its augmentation-filtration degree is therefore
kernel-checked directly from the word length.
-/

namespace Tahara

open scoped BigOperators

universe u

variable {G : Type u} [Group G]

/-- In a commutative monoid the deterministic sorted product agrees with the
ordinary product over the finite index set. -/
theorem orderedProduct_eq_finset_prod {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [CommMonoid M] (f : ι → M) :
    orderedProduct f = ∏ i, f i := by
  unfold orderedProduct
  have hp := (Finset.sort_perm_toList (· ≤ ·) (Finset.univ : Finset ι)).map f
  exact hp.prod_eq.trans (by simp)

/-- The ordered list containing `a i` copies of `g i` at each index. -/
def orderedPowerWord {ι : Type*} [Fintype ι] [LinearOrder ι]
    (g : ι → G) (a : ι → ℕ) : List G :=
  (Finset.univ.sort (· ≤ ·)).flatMap fun i => List.replicate (a i) (g i)

omit [Group G] in
theorem length_orderedPowerWord {ι : Type*} [Fintype ι] [LinearOrder ι]
    (g : ι → G) (a : ι → ℕ) :
    (orderedPowerWord g a).length = ∑ i, a i := by
  simp only [orderedPowerWord, List.length_flatMap, List.length_replicate]
  have hp := (Finset.sort_perm_toList (· ≤ ·) (Finset.univ : Finset ι)).map a
  exact hp.sum_eq.trans (by simp)

/-- Count a letter in an ordered power word, without an injectivity assumption. -/
theorem count_orderedPowerWord_eq_sum {I A : Type*} [Fintype I] [LinearOrder I]
    [DecidableEq A] (g : I → A) (a : I → ℕ) (x : A) :
    (orderedPowerWord g a).count x = ∑ i, if g i = x then a i else 0 := by
  classical
  unfold orderedPowerWord
  rw [List.count_flatMap]
  have hp := ((Finset.sort_perm_toList (· ≤ ·) (Finset.univ : Finset I)).map
    (fun i => (List.replicate (a i) (g i)).count x)).sum_eq
  exact hp.trans (by simp [List.count_replicate])

theorem count_orderedPowerWord {I A : Type*} [Fintype I] [LinearOrder I]
    [DecidableEq A] (g : I → A) (hg : Function.Injective g)
    (a : I → ℕ) (i : I) :
    (orderedPowerWord g a).count (g i) = a i := by
  classical
  simp [count_orderedPowerWord_eq_sum, hg.eq_iff]

theorem count_orderedPowerWord_eq_zero {I A : Type*}
    [Fintype I] [LinearOrder I] [DecidableEq A]
    (g : I → A) (a : I → ℕ) (x : A) (hx : ∀ i, x ≠ g i) :
    (orderedPowerWord g a).count x = 0 := by
  classical
  simp [count_orderedPowerWord_eq_sum, fun i => (hx i).symm]

theorem orderedPowerWord_pairwise {I A : Type*}
    [Fintype I] [LinearOrder I] [Preorder A]
    (g : I → A) (hg : Monotone g) (a : I → ℕ) :
    (orderedPowerWord g a).Pairwise (fun x y => x ≤ y) := by
  unfold orderedPowerWord
  generalize hindices : Finset.univ.sort (fun x y : I => x ≤ y) = indices
  have hsorted : indices.Pairwise (fun x y => x ≤ y) := by
    rw [← hindices]
    exact Finset.sort_sorted (fun x y : I => x ≤ y) Finset.univ
  clear hindices
  induction indices with
  | nil => simp
  | cons head tail ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      have hs := List.pairwise_cons.mp hsorted
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hs.2, ?_⟩
      intro x hx y hy
      have hx' : x = g head := List.eq_of_mem_replicate hx
      subst x
      rcases List.mem_flatMap.mp hy with ⟨j, hj, hy⟩
      have hy' : y = g j := List.eq_of_mem_replicate hy
      subst y
      exact hg (hs.1 j hj)

theorem sum_map_orderedPowerWord {I A : Type*}
    [Fintype I] [LinearOrder I] (g : I → A) (a : I → ℕ) (f : A → ℕ) :
    ((orderedPowerWord g a).map f).sum = ∑ i, a i * f (g i) := by
  unfold orderedPowerWord
  have hcalc : ∀ indices : List I,
      ((indices.flatMap fun i => List.replicate (a i) (g i)).map f).sum =
        (indices.map fun i => a i * f (g i)).sum := by
    intro indices
    induction indices with
    | nil => simp
    | cons head tail ih => simp [ih]
  rw [hcalc]
  have hp := (Finset.sort_perm_toList (fun x y : I => x ≤ y)
    (Finset.univ : Finset I)).map (fun i => a i * f (g i))
  rw [hp.sum_eq]
  simp

theorem deltaWord_orderedPowerWord {ι : Type*} [Fintype ι] [LinearOrder ι]
    (g : ι → G) (a : ι → ℕ) :
    deltaWord G (orderedPowerWord g a) =
      orderedProduct fun i => delta G (g i) ^ a i := by
  unfold orderedPowerWord orderedProduct deltaWord
  rw [List.map_flatMap]
  generalize (Finset.univ : Finset ι).sort (fun x y => x ≤ y) = l
  induction l with
  | nil => simp
  | cons i l ih =>
      simp only [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons]
      rw [ih]
      simp

/-- Ordered blocks can be concatenated when every letter of the first
block precedes every letter of the second. -/
theorem orderedPowerWord_before {I J A : Type*} [Fintype I] [LinearOrder I]
    [Fintype J] [LinearOrder J] [Preorder A]
    (g : I → A) (f : J → A) (a : I → ℕ) (b : J → ℕ)
    (h : ∀ i j, g i ≤ f j) :
    ∀ x ∈ orderedPowerWord g a, ∀ y ∈ orderedPowerWord f b, x ≤ y := by
  intro x hx y hy
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hy
  rw [List.eq_of_mem_replicate hi, List.eq_of_mem_replicate hj]
  exact h i j

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

/-- The fully bounded exponent grid used in D1--D7. -/
abbrev BasicExponent := FullyBoundedCoordinates C D

/-- The forward group word with the central coordinate written as powers of
fixed generators rather than through the abstract product equivalence. -/
noncomputable def basicGroupWord (a : BasicExponent C D) : G :=
  xWord C a.xExp * yWord C a.yExp * zWord C a.zExp *
    (orderedProduct fun i => (D.generator i : G) ^ (a.centralExp i).val)

theorem basicGroupWord_eq_forwardEval (a : BasicExponent C D) :
    basicGroupWord C D a =
      forwardNormalEval C ((fullyBoundedToNormal C D) a) := by
  letI : CommGroup (gamma G 4) := D.commGroup
  have hc :
      (orderedProduct fun i => D.generator i ^ (a.centralExp i).val : gamma G 4) =
        D.eval a.centralExp := by
    rw [orderedProduct_eq_finset_prod, ← D.generatorWord_eq_eval]
    rfl
  have hcG := congrArg Subtype.val hc
  have hcG' :
      orderedProduct (fun i => (D.generator i : G) ^ (a.centralExp i).val) =
        (D.eval a.centralExp : G) := by
    simpa [orderedProduct] using hcG
  change basicGroupWord C D a =
    xWord C a.xExp * yWord C a.yExp * zWord C a.zExp * (D.eval a.centralExp : G)
  rw [basicGroupWord, hcG']

/-- D1: the bounded grid is in bijection with the group, in exactly the
weight-increasing order needed by the collector and Pascal transforms. -/
noncomputable def basicGroupWordEquiv : BasicExponent C D ≃ G where
  toFun := basicGroupWord C D
  invFun := (fullyBoundedForwardNormalFormEquiv C D).symm
  left_inv a := by
    rw [basicGroupWord_eq_forwardEval]
    exact (fullyBoundedForwardNormalFormEquiv C D).symm_apply_apply a
  right_inv g := by
    rw [basicGroupWord_eq_forwardEval]
    exact (fullyBoundedForwardNormalFormEquiv C D).apply_symm_apply g

/-- The literal ordered word of group elements whose differences make the
basic product. -/
noncomputable def basicDeltaWord (a : BasicExponent C D) : List G :=
  orderedPowerWord C.x (fun i => (a.xExp i).val) ++
  orderedPowerWord C.y (fun k => (a.yExp k).val) ++
  orderedPowerWord C.z (fun l => (a.zExp l).val) ++
  orderedPowerWord (fun m => (D.generator m : G))
    (fun m => (a.centralExp m).val)

/-- Assigned lower-central weight of a basic exponent tuple. -/
def basicWeight (a : BasicExponent C D) : ℕ :=
  (∑ i, (a.xExp i).val) +
  2 * (∑ k, (a.yExp k).val) +
  3 * (∑ l, (a.zExp l).val) +
  4 * (∑ m, (a.centralExp m).val)

/-- The number of literal difference factors, without their lower-central
weights. -/
def basicLength (a : BasicExponent C D) : ℕ :=
  (∑ i, (a.xExp i).val) +
  (∑ k, (a.yExp k).val) +
  (∑ l, (a.zExp l).val) +
  (∑ m, (a.centralExp m).val)

theorem length_basicDeltaWord (a : BasicExponent C D) :
    (basicDeltaWord C D a).length = basicLength C D a := by
  simp [basicDeltaWord, basicLength, length_orderedPowerWord, add_assoc]

/-- The actual basic product in the integral group ring. -/
noncomputable def basicProduct (a : BasicExponent C D) : ZG G :=
  deltaWord G (basicDeltaWord C D a)

theorem basicProduct_eq_ordered_blocks (a : BasicExponent C D) :
    basicProduct C D a =
      orderedProduct (fun i => delta G (C.x i) ^ (a.xExp i).val) *
      orderedProduct (fun k => delta G (C.y k) ^ (a.yExp k).val) *
      orderedProduct (fun l => delta G (C.z l) ^ (a.zExp l).val) *
      orderedProduct (fun m => delta G (D.generator m : G) ^ (a.centralExp m).val) := by
  simp only [basicProduct, basicDeltaWord, deltaWord_append]
  rw [deltaWord_orderedPowerWord, deltaWord_orderedPowerWord,
    deltaWord_orderedPowerWord, deltaWord_orderedPowerWord]

/-- Every nonconstant basic product belongs to the augmentation power given
by its literal number of factors. -/
theorem basicProduct_mem_AugPow (a : BasicExponent C D)
    (ha : basicLength C D a ≠ 0) :
    basicProduct C D a ∈ AugPow G (basicLength C D a) := by
  rw [basicProduct, ← length_basicDeltaWord C D a]
  exact deltaWord_mem_AugPow G _ (by simpa [length_basicDeltaWord C D a] using ha)

theorem basicLength_le_basicWeight (a : BasicExponent C D) :
    basicLength C D a ≤ basicWeight C D a := by
  simp only [basicLength, basicWeight]
  omega

end CyclicCoordinates

end Tahara
