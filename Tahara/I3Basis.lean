import Tahara.BasicProductBasis
import Tahara.CyclicCollector
import Tahara.PowerReduction
import Tahara.WeightedIdentities
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The first integral generators of `I³`

This file starts the E-series construction of the integral basis of the
third augmentation power.  It isolates the terms of exponent at least two
in the full-power binomial identity and proves membership of Tahara's scaled
quadratic vectors without division.
-/

namespace Tahara

open scoped BigOperators

variable {G : Type*} [Group G]

/-- Turn a nonnegative integer strictly below `n` into its bounded natural
representative. -/
def boundedIntFin {n : ℕ} (z : ℤ) (hz : 0 ≤ z) (hlt : z < (n : ℤ)) : Fin n :=
  ⟨z.toNat, by
    have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    exact_mod_cast hcast ▸ hlt⟩

@[simp]
theorem boundedIntFin_val {n : ℕ} (z : ℤ) (hz : 0 ≤ z) (hlt : z < (n : ℤ)) :
    (boundedIntFin z hz hlt).val = z.toNat :=
  rfl

theorem pow_boundedIntFin {H : Type*} [Group H] (g : H)
    {n : ℕ} (z : ℤ) (hz : 0 ≤ z) (hlt : z < (n : ℤ)) :
    g ^ (boundedIntFin z hz hlt).val = g ^ z := by
  rw [boundedIntFin_val, ← zpow_natCast]
  congr 1
  exact Int.toNat_of_nonneg hz

/-- The terms of exponents `2, ..., m - 1` in the binomial expansion. -/
def higherBinomial {R : Type*} [Ring R] (B : R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m - 2), ((m.choose (k + 2) : ℕ) : ℤ) • B ^ (k + 2)

theorem lowerBinomial_eq_linear_add_higher {R : Type*} [Ring R]
    (B : R) {m : ℕ} (hm : 2 ≤ m) :
    lowerBinomial B m = (m : ℤ) • B + higherBinomial B m := by
  unfold lowerBinomial higherBinomial
  have hsplit : m - 1 = (m - 2) + 1 := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_succ']
  simp [Nat.add_assoc]
  abel

/-- The linear binomial term isolated as an exact integral identity. -/
theorem linear_delta_eq_power_delta_sub {g : G} {m : ℕ} (hm : 2 ≤ m) :
    (m : ℤ) • delta G g =
      delta G (g ^ m) - delta G g ^ m - higherBinomial (delta G g) m := by
  have hfull := delta_pow_eq_power_delta_sub_lower g (m := m) (by omega)
  rw [lowerBinomial_eq_linear_add_higher (delta G g) hm] at hfull
  rw [hfull]
  abel

/-- Every higher binomial term has augmentation degree at least two. -/
theorem higherBinomial_mem_AugPow_two {g : G} (m : ℕ) :
    higherBinomial (delta G g) m ∈ AugPow G 2 := by
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  have hpow := pow_mem_AugPow G (delta_mem_AugPow_one G g) (k + 2)
  exact AugPow_antitone_of_pos G (by decide) (by omega) hpow

namespace CyclicCoordinates

variable (C : CyclicCoordinates G)

theorem prod_choose_single_int {n : ℕ} (u : Fin n → ℕ)
    (i : Fin n) (k : ℕ) :
    (∏ j, ((u j).choose (if j = i then k else 0) : ℤ)) =
      ((u i).choose k : ℤ) := by
  classical
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The bounded exponent with the single X-coordinate `i` equal to `h` and
all other coordinates zero. -/
noncomputable def xOnlyBasicExponent (D : GammaFourCoordinates G)
    (i : Fin C.s) (h : Fin (C.d i)) : BasicExponent C D :=
  { zeroBasicExponent C D with
    xExp := fun j =>
      if hij : j = i then Fin.cast (congrArg C.d hij.symm) h
      else ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (C.d_ge_two j)⟩ }

@[simp]
theorem xOnlyBasicExponent_xExp_self (D : GammaFourCoordinates G)
    (i : Fin C.s) (h : Fin (C.d i)) :
    (xOnlyBasicExponent C D i h).xExp i = h := by
  simp [xOnlyBasicExponent]

@[simp]
theorem xOnlyBasicExponent_xExp_ne (D : GammaFourCoordinates G)
    (i j : Fin C.s) (h : Fin (C.d i)) (hji : j ≠ i) :
    ((xOnlyBasicExponent C D i h).xExp j).val = 0 := by
  simp [xOnlyBasicExponent, hji]

@[simp]
theorem xOnlyBasicExponent_yExp (D : GammaFourCoordinates G)
    (i : Fin C.s) (h : Fin (C.d i)) (k : Fin C.t) :
    ((xOnlyBasicExponent C D i h).yExp k).val = 0 :=
  rfl

@[simp]
theorem xOnlyBasicExponent_zExp (D : GammaFourCoordinates G)
    (i : Fin C.s) (h : Fin (C.d i)) (l : Fin C.r) :
    ((xOnlyBasicExponent C D i h).zExp l).val = 0 :=
  rfl

@[simp]
theorem xOnlyBasicExponent_centralExp (D : GammaFourCoordinates G)
    (i : Fin C.s) (h : Fin (C.d i)) (m : Fin D.q) :
    ((xOnlyBasicExponent C D i h).centralExp m).val = 0 :=
  rfl

theorem basicProduct_xOnlyBasicExponent (D : GammaFourCoordinates G)
    (i : Fin C.s) (h : Fin (C.d i)) :
    basicProduct C D (xOnlyBasicExponent C D i h) =
      delta G (C.x i) ^ h.val := by
  rw [basicProduct_eq_finBlocks]
  have hx :
      finOrderedProduct (fun j =>
        delta G (C.x j) ^ ((xOnlyBasicExponent C D i h).xExp j).val) =
        delta G (C.x i) ^ h.val := by
    have hprod := finOrderedProduct_eq_single
      (fun j => delta G (C.x j) ^
        ((xOnlyBasicExponent C D i h).xExp j).val) i (by
          intro j hji
          simp [xOnlyBasicExponent_xExp_ne C D i j h hji])
    simpa using hprod
  have hy :
      finOrderedProduct (fun k =>
        delta G (C.y k) ^ ((xOnlyBasicExponent C D i h).yExp k).val) = 1 := by
    apply finOrderedProduct_eq_one
    intro k
    simp
  have hz :
      finOrderedProduct (fun l =>
        delta G (C.z l) ^ ((xOnlyBasicExponent C D i h).zExp l).val) = 1 := by
    apply finOrderedProduct_eq_one
    intro l
    simp
  have hc :
      finOrderedProduct (fun m =>
        delta G (D.generator m : G) ^
          ((xOnlyBasicExponent C D i h).centralExp m).val) = 1 := by
    apply finOrderedProduct_eq_one
    intro m
    simp
  rw [hx, hy, hz, hc]
  simp

theorem xOnlyBasicExponent_eq_iff (D : GammaFourCoordinates G)
    (i : Fin C.s) (h k : Fin (C.d i)) :
    xOnlyBasicExponent C D i h = xOnlyBasicExponent C D i k ↔ h = k := by
  constructor
  · intro heq
    have hi := congrArg (fun a : BasicExponent C D => a.xExp i) heq
    simpa using hi
  · intro heq
    cases heq
    rfl

theorem xOnlyBasicExponent_ne_zero (D : GammaFourCoordinates G)
    (i : Fin C.s) (h : Fin (C.d i)) (hh : h.val ≠ 0) :
    xOnlyBasicExponent C D i h ≠ zeroBasicExponent C D := by
  intro heq
  have hi := congrArg (fun a => (a.xExp i).val) heq
  simp at hi
  exact hh hi

/-- A bounded pure X-power is literally one vector of the basic-product
basis, so all of its coordinates are Kronecker deltas. -/
theorem basicProductBasis_repr_x_pow (D : GammaFourCoordinates G)
    (i : Fin C.s) {n : ℕ} (hn : n < C.d i) (h : Fin (C.d i)) :
    (basicProductBasis C D).repr (delta G (C.x i) ^ n)
        (xOnlyBasicExponent C D i h) =
      if h.val = n then 1 else 0 := by
  rw [← basicProduct_xOnlyBasicExponent C D i ⟨n, hn⟩]
  rw [basicProductBasis_repr_basicProduct]
  by_cases heq :
      xOnlyBasicExponent C D i h = xOnlyBasicExponent C D i ⟨n, hn⟩
  · have hfin : h = ⟨n, hn⟩ :=
      (xOnlyBasicExponent_eq_iff C D i h ⟨n, hn⟩).mp heq
    have hval : h.val = n := congrArg Fin.val hfin
    simp [heq, hval]
  · have hval : h.val ≠ n := by
      intro hval
      apply heq
      apply (xOnlyBasicExponent_eq_iff C D i h ⟨n, hn⟩).mpr
      exact Fin.ext hval
    simp [heq, hval]

/-- The basic monomial `X_i`. -/
noncomputable def xLinearBasicExponent (D : GammaFourCoordinates G)
    (i : Fin C.s) : BasicExponent C D :=
  xOnlyBasicExponent C D i
    ⟨1, C.d_ge_two i⟩

/-- The basic monomial `X_i²`, available when its cyclic bound is at least
three. -/
noncomputable def xSquareBasicExponent (D : GammaFourCoordinates G)
    (i : Fin C.s) (hi : 3 ≤ C.d i) : BasicExponent C D :=
  xOnlyBasicExponent C D i ⟨2, hi⟩

/-- The basic off-diagonal quadratic monomial `X_i X_j`, with its factors
in the prescribed order. -/
noncomputable def xPairBasicExponent (D : GammaFourCoordinates G)
    (i j : Fin C.s) (hij : i < j) : BasicExponent C D :=
  { zeroBasicExponent C D with
    xExp := fun l =>
      if hli : l = i then Fin.cast (congrArg C.d hli.symm) ⟨1, C.d_ge_two i⟩
      else if hlj : l = j then
        Fin.cast (congrArg C.d hlj.symm) ⟨1, C.d_ge_two j⟩
      else ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (C.d_ge_two l)⟩ }

@[simp]
theorem xPairBasicExponent_xExp_left (D : GammaFourCoordinates G)
    (i j : Fin C.s) (hij : i < j) :
    ((xPairBasicExponent C D i j hij).xExp i).val = 1 := by
  simp [xPairBasicExponent]

@[simp]
theorem xPairBasicExponent_xExp_right (D : GammaFourCoordinates G)
    (i j : Fin C.s) (hij : i < j) :
    ((xPairBasicExponent C D i j hij).xExp j).val = 1 := by
  simp [xPairBasicExponent, ne_of_gt hij]

@[simp]
theorem xPairBasicExponent_xExp_ne (D : GammaFourCoordinates G)
    (i j l : Fin C.s) (hij : i < j) (hli : l ≠ i) (hlj : l ≠ j) :
    ((xPairBasicExponent C D i j hij).xExp l).val = 0 := by
  simp [xPairBasicExponent, hli, hlj]

theorem xPairBasicExponent_xExp_eq_one_iff
    (D : GammaFourCoordinates G) (i j l : Fin C.s) (hij : i < j) :
    ((xPairBasicExponent C D i j hij).xExp l).val = 1 ↔
      l = i ∨ l = j := by
  by_cases hli : l = i
  · subst l
    simp
  · by_cases hlj : l = j
    · subst l
      simp [hli]
    · simp [
        hli, hlj]

theorem xPairBasicExponent_injective (D : GammaFourCoordinates G)
    {i j k l : Fin C.s} {hij : i < j} {hkl : k < l}
    (heq : xPairBasicExponent C D i j hij =
      xPairBasicExponent C D k l hkl) :
    i = k ∧ j = l := by
  have hiVal : ((xPairBasicExponent C D k l hkl).xExp i).val = 1 := by
    rw [← heq]
    simp
  have hkVal : ((xPairBasicExponent C D i j hij).xExp k).val = 1 := by
    rw [heq]
    simp
  have hi := (xPairBasicExponent_xExp_eq_one_iff C D k l i hkl).mp hiVal
  have hk := (xPairBasicExponent_xExp_eq_one_iff C D i j k hij).mp hkVal
  have hik : i = k := by
    rcases hi with hik | hil
    · exact hik
    · rcases hk with hki | hkj
      · exact hki.symm
      · subst l
        subst k
        omega
  subst k
  have hjVal : ((xPairBasicExponent C D i l hkl).xExp j).val = 1 := by
    rw [← heq]
    simp
  have hj := (xPairBasicExponent_xExp_eq_one_iff C D i l j hkl).mp hjVal
  refine ⟨rfl, ?_⟩
  rcases hj with hji | hjl
  · omega
  · exact hjl

theorem basicProduct_xPairBasicExponent (D : GammaFourCoordinates G)
    (i j : Fin C.s) (hij : i < j) :
    basicProduct C D (xPairBasicExponent C D i j hij) =
      delta G (C.x i) * delta G (C.x j) := by
  rw [basicProduct_eq_finBlocks]
  have hx :
      finOrderedProduct (fun l =>
        delta G (C.x l) ^ ((xPairBasicExponent C D i j hij).xExp l).val) =
        delta G (C.x i) * delta G (C.x j) := by
    have hprod := finOrderedProduct_eq_pair
      (fun l => delta G (C.x l) ^
        ((xPairBasicExponent C D i j hij).xExp l).val) i j hij (by
          intro l hli hlj
          simp [xPairBasicExponent_xExp_ne C D i j l hij hli hlj])
    simpa using hprod
  have hy :
      finOrderedProduct (fun k =>
        delta G (C.y k) ^ ((xPairBasicExponent C D i j hij).yExp k).val) = 1 := by
    apply finOrderedProduct_eq_one
    intro k
    simp [xPairBasicExponent]
  have hz :
      finOrderedProduct (fun l =>
        delta G (C.z l) ^ ((xPairBasicExponent C D i j hij).zExp l).val) = 1 := by
    apply finOrderedProduct_eq_one
    intro l
    simp [xPairBasicExponent]
  have hc :
      finOrderedProduct (fun m =>
        delta G (D.generator m : G) ^
          ((xPairBasicExponent C D i j hij).centralExp m).val) = 1 := by
    apply finOrderedProduct_eq_one
    intro m
    simp [xPairBasicExponent]
  rw [hx, hy, hz, hc]
  simp

/-- The bounded exponent with the single Y-coordinate `k` equal to `h`. -/
noncomputable def yOnlyBasicExponent (D : GammaFourCoordinates G)
    (k : Fin C.t) (h : Fin (C.e k)) : BasicExponent C D :=
  { zeroBasicExponent C D with
    yExp := fun l =>
      if hlk : l = k then Fin.cast (congrArg C.e hlk.symm) h
      else ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (C.e_ge_two l)⟩ }

/-- The basic monomial `Y_k`. -/
noncomputable def yLinearBasicExponent (D : GammaFourCoordinates G)
    (k : Fin C.t) : BasicExponent C D :=
  yOnlyBasicExponent C D k ⟨1, C.e_ge_two k⟩

@[simp]
theorem yLinearBasicExponent_yExp_self (D : GammaFourCoordinates G)
    (k : Fin C.t) :
    ((yLinearBasicExponent C D k).yExp k).val = 1 := by
  simp [yLinearBasicExponent, yOnlyBasicExponent]

@[simp]
theorem yLinearBasicExponent_yExp_ne (D : GammaFourCoordinates G)
    (k l : Fin C.t) (hlk : l ≠ k) :
    ((yLinearBasicExponent C D k).yExp l).val = 0 := by
  simp [yLinearBasicExponent, yOnlyBasicExponent, hlk]

@[simp]
theorem yLinearBasicExponent_xExp (D : GammaFourCoordinates G)
    (k : Fin C.t) (i : Fin C.s) :
    ((yLinearBasicExponent C D k).xExp i).val = 0 :=
  rfl

@[simp]
theorem yLinearBasicExponent_zExp (D : GammaFourCoordinates G)
    (k : Fin C.t) (l : Fin C.r) :
    ((yLinearBasicExponent C D k).zExp l).val = 0 :=
  rfl

@[simp]
theorem yLinearBasicExponent_centralExp (D : GammaFourCoordinates G)
    (k : Fin C.t) (m : Fin D.q) :
    ((yLinearBasicExponent C D k).centralExp m).val = 0 :=
  rfl

theorem yOnlyBasicExponent_eq_iff (D : GammaFourCoordinates G)
    (k : Fin C.t) (h l : Fin (C.e k)) :
    yOnlyBasicExponent C D k h = yOnlyBasicExponent C D k l ↔ h = l := by
  constructor
  · intro heq
    have hk := congrArg (fun a : BasicExponent C D => a.yExp k) heq
    simpa [yOnlyBasicExponent] using hk
  · intro heq
    cases heq
    rfl

theorem basicProduct_yOnlyBasicExponent (D : GammaFourCoordinates G)
    (k : Fin C.t) (h : Fin (C.e k)) :
    basicProduct C D (yOnlyBasicExponent C D k h) =
      delta G (C.y k) ^ h.val := by
  rw [basicProduct_eq_finBlocks]
  have hx :
      finOrderedProduct (fun i =>
        delta G (C.x i) ^ ((yOnlyBasicExponent C D k h).xExp i).val) = 1 := by
    apply finOrderedProduct_eq_one
    intro i
    simp [yOnlyBasicExponent]
  have hy :
      finOrderedProduct (fun l =>
        delta G (C.y l) ^ ((yOnlyBasicExponent C D k h).yExp l).val) =
        delta G (C.y k) ^ h.val := by
    have hprod := finOrderedProduct_eq_single
      (fun l => delta G (C.y l) ^
        ((yOnlyBasicExponent C D k h).yExp l).val) k (by
          intro l hlk
          simp [yOnlyBasicExponent, hlk])
    simpa [yOnlyBasicExponent] using hprod
  have hz :
      finOrderedProduct (fun l =>
        delta G (C.z l) ^ ((yOnlyBasicExponent C D k h).zExp l).val) = 1 := by
    apply finOrderedProduct_eq_one
    intro l
    simp [yOnlyBasicExponent]
  have hc :
      finOrderedProduct (fun m =>
        delta G (D.generator m : G) ^
          ((yOnlyBasicExponent C D k h).centralExp m).val) = 1 := by
    apply finOrderedProduct_eq_one
    intro m
    simp [yOnlyBasicExponent]
  rw [hx, hy, hz, hc]
  simp

theorem basicProductBasis_repr_y_pow (D : GammaFourCoordinates G)
    (k : Fin C.t) {n : ℕ} (hn : n < C.e k) (h : Fin (C.e k)) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ n)
        (yOnlyBasicExponent C D k h) =
      if h.val = n then 1 else 0 := by
  rw [← basicProduct_yOnlyBasicExponent C D k ⟨n, hn⟩]
  rw [basicProductBasis_repr_basicProduct]
  by_cases heq :
      yOnlyBasicExponent C D k h = yOnlyBasicExponent C D k ⟨n, hn⟩
  · have hfin : h = ⟨n, hn⟩ :=
      (yOnlyBasicExponent_eq_iff C D k h ⟨n, hn⟩).mp heq
    have hval : h.val = n := congrArg Fin.val hfin
    simp [heq, hval]
  · have hval : h.val ≠ n := by
      intro hval
      apply heq
      apply (yOnlyBasicExponent_eq_iff C D k h ⟨n, hn⟩).mpr
      exact Fin.ext hval
    simp [heq, hval]

theorem yLinearBasicExponent_ne_yOnly_of_ne
    (D : GammaFourCoordinates G) (k l : Fin C.t) (hlk : l ≠ k)
    (h : Fin (C.e k)) :
    yLinearBasicExponent C D l ≠ yOnlyBasicExponent C D k h := by
  intro heq
  have hl := congrArg
    (fun a : BasicExponent C D => (a.yExp l).val) heq
  simp [yLinearBasicExponent, yOnlyBasicExponent, hlk] at hl

theorem basicProductBasis_repr_y_pow_at_other_yLinear
    (D : GammaFourCoordinates G) (k l : Fin C.t) (hlk : l ≠ k)
    {n : ℕ} (hn : n < C.e k) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ n)
      (yLinearBasicExponent C D l) = 0 := by
  rw [← basicProduct_yOnlyBasicExponent C D k ⟨n, hn⟩]
  rw [basicProductBasis_repr_basicProduct]
  simp [yLinearBasicExponent_ne_yOnly_of_ne C D k l hlk ⟨n, hn⟩]

theorem xLinearBasicExponent_ne_yOnly
    (D : GammaFourCoordinates G) (i : Fin C.s) (k : Fin C.t)
    (h : Fin (C.e k)) :
    xLinearBasicExponent C D i ≠ yOnlyBasicExponent C D k h := by
  intro heq
  have hi := congrArg
    (fun a : BasicExponent C D => (a.xExp i).val) heq
  simp [xLinearBasicExponent, xOnlyBasicExponent, yOnlyBasicExponent] at hi

theorem basicProductBasis_repr_y_pow_at_xLinear
    (D : GammaFourCoordinates G) (k : Fin C.t) (i : Fin C.s)
    {n : ℕ} (hn : n < C.e k) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ n)
      (xLinearBasicExponent C D i) = 0 := by
  rw [← basicProduct_yOnlyBasicExponent C D k ⟨n, hn⟩]
  rw [basicProductBasis_repr_basicProduct]
  simp [xLinearBasicExponent_ne_yOnly C D i k ⟨n, hn⟩]

theorem xSquareBasicExponent_ne_yOnly
    (D : GammaFourCoordinates G) (i : Fin C.s) (hi : 3 ≤ C.d i)
    (k : Fin C.t) (h : Fin (C.e k)) :
    xSquareBasicExponent C D i hi ≠ yOnlyBasicExponent C D k h := by
  intro heq
  have hi' := congrArg
    (fun a : BasicExponent C D => (a.xExp i).val) heq
  simp [xSquareBasicExponent, xOnlyBasicExponent, yOnlyBasicExponent] at hi'

theorem basicProductBasis_repr_y_pow_at_xSquare
    (D : GammaFourCoordinates G) (k : Fin C.t)
    (i : Fin C.s) (hi : 3 ≤ C.d i) {n : ℕ} (hn : n < C.e k) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ n)
      (xSquareBasicExponent C D i hi) = 0 := by
  rw [← basicProduct_yOnlyBasicExponent C D k ⟨n, hn⟩]
  rw [basicProductBasis_repr_basicProduct]
  simp [xSquareBasicExponent_ne_yOnly C D i hi k ⟨n, hn⟩]

theorem xPairBasicExponent_ne_yOnly
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hij : i < j)
    (k : Fin C.t) (h : Fin (C.e k)) :
    xPairBasicExponent C D i j hij ≠ yOnlyBasicExponent C D k h := by
  intro heq
  have hi := congrArg
    (fun a : BasicExponent C D => (a.xExp i).val) heq
  simp [yOnlyBasicExponent] at hi

theorem basicProductBasis_repr_y_pow_at_xPair
    (D : GammaFourCoordinates G) (k : Fin C.t)
    (i j : Fin C.s) (hij : i < j) {n : ℕ} (hn : n < C.e k) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ n)
      (xPairBasicExponent C D i j hij) = 0 := by
  rw [← basicProduct_yOnlyBasicExponent C D k ⟨n, hn⟩]
  rw [basicProductBasis_repr_basicProduct]
  simp [xPairBasicExponent_ne_yOnly C D i j hij k ⟨n, hn⟩]

@[simp]
theorem basicProduct_xLinearBasicExponent (D : GammaFourCoordinates G)
    (i : Fin C.s) :
    basicProduct C D (xLinearBasicExponent C D i) = delta G (C.x i) := by
  simp [xLinearBasicExponent, basicProduct_xOnlyBasicExponent]

@[simp]
theorem basicProduct_xSquareBasicExponent (D : GammaFourCoordinates G)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    basicProduct C D (xSquareBasicExponent C D i hi) =
      delta G (C.x i) ^ 2 := by
  simp [xSquareBasicExponent, basicProduct_xOnlyBasicExponent]

theorem xLinearBasicExponent_ne_xOnly_of_ne
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hij : j ≠ i)
    (h : Fin (C.d i)) :
    xLinearBasicExponent C D j ≠ xOnlyBasicExponent C D i h := by
  intro heq
  have hj := congrArg
    (fun a : BasicExponent C D => (a.xExp j).val) heq
  simp [xLinearBasicExponent, xOnlyBasicExponent, hij] at hj

theorem basicProductBasis_repr_x_pow_at_other_xLinear
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hji : j ≠ i)
    {n : ℕ} (hn : n < C.d i) :
    (basicProductBasis C D).repr (delta G (C.x i) ^ n)
      (xLinearBasicExponent C D j) = 0 := by
  rw [← basicProduct_xOnlyBasicExponent C D i ⟨n, hn⟩]
  rw [basicProductBasis_repr_basicProduct]
  simp [xLinearBasicExponent_ne_xOnly_of_ne C D i j hji ⟨n, hn⟩]

/-- Weakly ordered pairs of weight-one indices. -/
abbrev OrderedXPair := {p : Fin C.s × Fin C.s // p.1 ≤ p.2}

def diagonalOrderedXPair (i : Fin C.s) : OrderedXPair C :=
  ⟨(i, i), le_rfl⟩

/-- The four families in Tahara's proposed basis (9.1): retained X-powers,
retained Y-powers, scaled quadratic vectors, and high basic products. -/
abbrev I3GeneratorIndex (D : GammaFourCoordinates G) :=
  {i : Fin C.s // 3 ≤ C.d i} ⊕
    Fin C.t ⊕ OrderedXPair C ⊕
      {a : BasicExponent C D // 3 ≤ basicWeight C D a}

/-- Tahara's scaled quadratic vector attached to a weakly ordered pair. -/
noncomputable def scaledQuadraticValue (p : OrderedXPair C) : ZG G :=
  (C.d p.1.1 : ℤ) • (delta G (C.x p.1.1) * delta G (C.x p.1.2))

/-- Ambient group-ring value of one proposed `I³` basis generator. -/
noncomputable def i3GeneratorValue (D : GammaFourCoordinates G) :
    I3GeneratorIndex C D → ZG G
  | Sum.inl i => delta G (C.x i.1) ^ C.d i.1
  | Sum.inr (Sum.inl k) => delta G (C.y k) ^ C.e k
  | Sum.inr (Sum.inr (Sum.inl p)) => scaledQuadraticValue C p
  | Sum.inr (Sum.inr (Sum.inr a)) => basicProduct C D a.1

/-- The explicit bounded normal exponent of `x_i ^ d_i`: its X-block is
zero, its Y/Z blocks are the structural coefficients, and its central block
is the exact fourth-layer remainder. -/
noncomputable def xPowerBasicExponent (D : GammaFourCoordinates G)
    (i : Fin C.s) : BasicExponent C D :=
  { zeroBasicExponent C D with
    yExp := fun k => boundedIntFin (C.b i k) (C.b_nonneg i k) (C.b_lt i k)
    zExp := fun l => boundedIntFin (C.c i l) (C.c_nonneg i l) (C.c_lt i l)
    centralExp := D.coordinates (xPowerRemainder C i) }

/-- The exact bounded normal exponent of `y_k ^ e_k`. -/
noncomputable def yPowerBasicExponent (D : GammaFourCoordinates G)
    (k : Fin C.t) : BasicExponent C D :=
  { zeroBasicExponent C D with
    zExp := fun l => boundedIntFin (C.deltaCoeff k l)
      (C.delta_nonneg k l) (C.delta_lt k l)
    centralExp := D.coordinates (yPowerRemainder C k) }

theorem xPowerBasicExponent_pascal_xLinear (D : GammaFourCoordinates G)
    (i : Fin C.s) :
    basicPascalCoeff C D (xPowerBasicExponent C D i)
      (xLinearBasicExponent C D i) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, xPowerBasicExponent,
    xLinearBasicExponent, xOnlyBasicExponent, zeroBasicExponent_xExp,
    zeroBasicExponent_zExp, zeroBasicExponent_centralExp,
    Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem xPowerBasicExponent_pascal_xLinear_any
    (D : GammaFourCoordinates G) (i j : Fin C.s) :
    basicPascalCoeff C D (xPowerBasicExponent C D i)
      (xLinearBasicExponent C D j) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, xPowerBasicExponent,
    xLinearBasicExponent, xOnlyBasicExponent, zeroBasicExponent_xExp,
    zeroBasicExponent_zExp, zeroBasicExponent_centralExp,
    Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hlj
    simp [hlj]
  · simp

theorem xPowerBasicExponent_pascal_xSquare (D : GammaFourCoordinates G)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    basicPascalCoeff C D (xPowerBasicExponent C D i)
      (xSquareBasicExponent C D i hi) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, xPowerBasicExponent,
    xSquareBasicExponent, xOnlyBasicExponent, zeroBasicExponent_xExp,
    zeroBasicExponent_zExp, zeroBasicExponent_centralExp,
    Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem xPowerBasicExponent_pascal_yLinear (D : GammaFourCoordinates G)
    (i : Fin C.s) (k : Fin C.t) :
    basicPascalCoeff C D (xPowerBasicExponent C D i)
      (yLinearBasicExponent C D k) = C.b i k := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, xPowerBasicExponent,
    yLinearBasicExponent, yOnlyBasicExponent, zeroBasicExponent_xExp,
    zeroBasicExponent_zExp, zeroBasicExponent_centralExp,
    boundedIntFin_val, Nat.choose_zero_right, Nat.cast_one,
    Finset.prod_const_one, one_mul, mul_one]
  rw [Finset.prod_eq_single k]
  · simp [C.b_nonneg i k]
  · intro l _ hlk
    simp [hlk]
  · simp

theorem yPowerBasicExponent_pascal_yLinear (D : GammaFourCoordinates G)
    (k : Fin C.t) :
    basicPascalCoeff C D (yPowerBasicExponent C D k)
      (yLinearBasicExponent C D k) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, yPowerBasicExponent,
    yLinearBasicExponent, yOnlyBasicExponent, zeroBasicExponent_xExp,
    zeroBasicExponent_yExp, Nat.choose_zero_right, Nat.cast_one,
    Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single k]
  · simp
  · intro l _ hlk
    simp [hlk]
  · simp

theorem yPowerBasicExponent_pascal_yLinear_any
    (D : GammaFourCoordinates G) (k l : Fin C.t) :
    basicPascalCoeff C D (yPowerBasicExponent C D k)
      (yLinearBasicExponent C D l) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, yPowerBasicExponent,
    yLinearBasicExponent, yOnlyBasicExponent, zeroBasicExponent_xExp,
    zeroBasicExponent_yExp, Nat.choose_zero_right, Nat.cast_one,
    Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single l]
  · simp
  · intro m _ hml
    simp [hml]
  · simp

theorem yPowerBasicExponent_pascal_xLinear (D : GammaFourCoordinates G)
    (k : Fin C.t) (i : Fin C.s) :
    basicPascalCoeff C D (yPowerBasicExponent C D k)
      (xLinearBasicExponent C D i) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, yPowerBasicExponent,
    xLinearBasicExponent, xOnlyBasicExponent, zeroBasicExponent_xExp,
    zeroBasicExponent_yExp, Nat.choose_zero_right, Nat.cast_one,
    Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem yPowerBasicExponent_pascal_xSquare (D : GammaFourCoordinates G)
    (k : Fin C.t) (i : Fin C.s) (hi : 3 ≤ C.d i) :
    basicPascalCoeff C D (yPowerBasicExponent C D k)
      (xSquareBasicExponent C D i hi) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, yPowerBasicExponent,
    xSquareBasicExponent, xOnlyBasicExponent, zeroBasicExponent_xExp,
    zeroBasicExponent_yExp, Nat.choose_zero_right, Nat.cast_one,
    Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem yPowerBasicExponent_pascal_xPair (D : GammaFourCoordinates G)
    (k : Fin C.t) (i j : Fin C.s) (hij : i < j) :
    basicPascalCoeff C D (yPowerBasicExponent C D k)
      (xPairBasicExponent C D i j hij) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, yPowerBasicExponent,
    zeroBasicExponent_xExp, zeroBasicExponent_yExp,
    ]
  have hx :
      (∏ l, ((0 : ℕ).choose
        ((xPairBasicExponent C D i j hij).xExp l).val : ℤ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [xPairBasicExponent_xExp_left]
    simp
  rw [hx]
  simp

theorem xLinearBasicExponent_ne_zero (D : GammaFourCoordinates G)
    (i : Fin C.s) :
    xLinearBasicExponent C D i ≠ zeroBasicExponent C D := by
  apply xOnlyBasicExponent_ne_zero C D i
  simp []

theorem xSquareBasicExponent_ne_zero (D : GammaFourCoordinates G)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    xSquareBasicExponent C D i hi ≠ zeroBasicExponent C D := by
  apply xOnlyBasicExponent_ne_zero C D i
  simp []

theorem yLinearBasicExponent_ne_zero (D : GammaFourCoordinates G)
    (k : Fin C.t) :
    yLinearBasicExponent C D k ≠ zeroBasicExponent C D := by
  intro heq
  have hk := congrArg
    (fun a : BasicExponent C D => (a.yExp k).val) heq
  simp at hk

theorem basicGroupWord_xPowerBasicExponent (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) :
    basicGroupWord C D (xPowerBasicExponent C D i) = C.x i ^ C.d i := by
  rw [basicGroupWord_eq_forwardEval]
  change xWord C (xPowerBasicExponent C D i).xExp *
      yWord C (xPowerBasicExponent C D i).yExp *
      zWord C (xPowerBasicExponent C D i).zExp *
      (D.eval (xPowerBasicExponent C D i).centralExp : G) = C.x i ^ C.d i
  have hx : xWord C (xPowerBasicExponent C D i).xExp = 1 := by
    simp [xPowerBasicExponent, xWord, orderedProduct]
  have hy : yWord C (xPowerBasicExponent C D i).yExp =
      orderedProduct (fun k => C.y k ^ C.b i k) := by
    unfold yWord
    apply congrArg List.prod
    apply List.map_congr_left
    intro k hk
    exact pow_boundedIntFin (C.y k) (C.b i k) (C.b_nonneg i k) (C.b_lt i k)
  have hz : zWord C (xPowerBasicExponent C D i).zExp =
      orderedProduct (fun l => C.z l ^ C.c i l) := by
    unfold zWord
    apply congrArg List.prod
    apply List.map_congr_left
    intro l hl
    exact pow_boundedIntFin (C.z l) (C.c i l) (C.c_nonneg i l) (C.c_lt i l)
  rw [hx, one_mul, hy, hz]
  simp only [xPowerBasicExponent, GammaFourCoordinates.eval_coordinates]
  rw [x_power_eq_structure_mul_remainder C hclass i]
  rfl

theorem basicGroupWord_yPowerBasicExponent (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥) (k : Fin C.t) :
    basicGroupWord C D (yPowerBasicExponent C D k) = C.y k ^ C.e k := by
  rw [basicGroupWord_eq_forwardEval]
  change xWord C (yPowerBasicExponent C D k).xExp *
      yWord C (yPowerBasicExponent C D k).yExp *
      zWord C (yPowerBasicExponent C D k).zExp *
      (D.eval (yPowerBasicExponent C D k).centralExp : G) = C.y k ^ C.e k
  have hx : xWord C (yPowerBasicExponent C D k).xExp = 1 := by
    simp [yPowerBasicExponent, xWord, orderedProduct]
  have hy : yWord C (yPowerBasicExponent C D k).yExp = 1 := by
    simp [yPowerBasicExponent, yWord, orderedProduct]
  have hz : zWord C (yPowerBasicExponent C D k).zExp =
      orderedProduct (fun l => C.z l ^ C.deltaCoeff k l) := by
    unfold zWord
    apply congrArg List.prod
    apply List.map_congr_left
    intro l hl
    exact pow_boundedIntFin (C.z l) (C.deltaCoeff k l)
      (C.delta_nonneg k l) (C.delta_lt k l)
  rw [hx, one_mul, hy, one_mul, hz]
  simp only [yPowerBasicExponent, GammaFourCoordinates.eval_coordinates]
  rw [y_power_eq_structure_mul_remainder C hclass k]
  rfl

/-- Coordinates of the normal form of `x_i ^ d_i`, with the constant
coordinate removed exactly rather than modulo any augmentation power. -/
theorem basicProductBasis_repr_delta_x_full_normal
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (a : BasicExponent C D) :
    (basicProductBasis C D).repr (delta G (C.x i ^ C.d i)) a =
      basicPascalCoeff C D (xPowerBasicExponent C D i) a -
        (if a = zeroBasicExponent C D then 1 else 0) := by
  have hdelta :
      delta G (C.x i ^ C.d i) =
        groupBasisElement C D (xPowerBasicExponent C D i) - 1 := by
    rw [groupBasisElement, basicGroupWord_xPowerBasicExponent C D hclass i]
    rfl
  rw [hdelta, map_sub]
  change
    (basicProductBasis C D).repr
        (groupBasisElement C D (xPowerBasicExponent C D i)) a -
      (basicProductBasis C D).repr (1 : ZG G) a = _
  rw [basicProductBasis_repr_groupBasisElement,
    basicProductBasis_repr_one]

theorem basicProductBasis_repr_delta_x_full_at_xLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) :
    (basicProductBasis C D).repr (delta G (C.x i ^ C.d i))
      (xLinearBasicExponent C D i) = 0 := by
  rw [basicProductBasis_repr_delta_x_full_normal C D hclass]
  rw [xPowerBasicExponent_pascal_xLinear]
  simp [xLinearBasicExponent_ne_zero C D i]

theorem basicProductBasis_repr_delta_x_full_at_xLinear_any
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) :
    (basicProductBasis C D).repr (delta G (C.x i ^ C.d i))
      (xLinearBasicExponent C D j) = 0 := by
  rw [basicProductBasis_repr_delta_x_full_normal C D hclass]
  rw [xPowerBasicExponent_pascal_xLinear_any]
  simp [xLinearBasicExponent_ne_zero C D j]

theorem basicProductBasis_repr_delta_x_full_at_xSquare
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    (basicProductBasis C D).repr (delta G (C.x i ^ C.d i))
      (xSquareBasicExponent C D i hi) = 0 := by
  rw [basicProductBasis_repr_delta_x_full_normal C D hclass]
  rw [xPowerBasicExponent_pascal_xSquare]
  simp [xSquareBasicExponent_ne_zero C D i hi]

theorem basicProductBasis_repr_delta_x_full_at_yLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    (basicProductBasis C D).repr (delta G (C.x i ^ C.d i))
      (yLinearBasicExponent C D k) = C.b i k := by
  rw [basicProductBasis_repr_delta_x_full_normal C D hclass]
  rw [xPowerBasicExponent_pascal_yLinear]
  simp [yLinearBasicExponent_ne_zero C D k]

theorem basicProductBasis_repr_delta_y_full_normal
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) (a : BasicExponent C D) :
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k)) a =
      basicPascalCoeff C D (yPowerBasicExponent C D k) a -
        (if a = zeroBasicExponent C D then 1 else 0) := by
  have hdelta :
      delta G (C.y k ^ C.e k) =
        groupBasisElement C D (yPowerBasicExponent C D k) - 1 := by
    rw [groupBasisElement, basicGroupWord_yPowerBasicExponent C D hclass k]
    rfl
  rw [hdelta, map_sub]
  change
    (basicProductBasis C D).repr
        (groupBasisElement C D (yPowerBasicExponent C D k)) a -
      (basicProductBasis C D).repr (1 : ZG G) a = _
  rw [basicProductBasis_repr_groupBasisElement,
    basicProductBasis_repr_one]

theorem basicProductBasis_repr_delta_y_full_at_yLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) :
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
      (yLinearBasicExponent C D k) = 0 := by
  rw [basicProductBasis_repr_delta_y_full_normal C D hclass]
  rw [yPowerBasicExponent_pascal_yLinear]
  simp [yLinearBasicExponent_ne_zero C D k]

theorem basicProductBasis_repr_delta_y_full_at_xLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) (i : Fin C.s) :
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
      (xLinearBasicExponent C D i) = 0 := by
  rw [basicProductBasis_repr_delta_y_full_normal C D hclass]
  rw [yPowerBasicExponent_pascal_xLinear]
  simp [xLinearBasicExponent_ne_zero C D i]

theorem basicProductBasis_repr_y_lowerBinomial_at_xLinear
    (D : GammaFourCoordinates G) (k : Fin C.t) (i : Fin C.s) :
    (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
        (xLinearBasicExponent C D i) = 0 := by
  unfold lowerBinomial
  simp only [map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul]
  apply Finset.sum_eq_zero
  intro n hn
  have hnlt : n + 1 < C.e k := by
    have := Finset.mem_range.mp hn
    omega
  rw [basicProductBasis_repr_y_pow_at_xLinear C D k i hnlt]
  simp

theorem basicProductBasis_repr_y_full_at_xLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) (i : Fin C.s) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ C.e k)
      (xLinearBasicExponent C D i) = 0 := by
  rw [delta_pow_eq_power_delta_sub_lower (C.y k) (by
    have := C.e_ge_two k
    omega)]
  rw [map_sub]
  change
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
        (xLinearBasicExponent C D i) -
      (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
          (xLinearBasicExponent C D i) = _
  rw [basicProductBasis_repr_delta_y_full_at_xLinear C D hclass,
    basicProductBasis_repr_y_lowerBinomial_at_xLinear]
  simp

theorem basicProductBasis_repr_delta_y_full_at_xSquare
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) (i : Fin C.s) (hi : 3 ≤ C.d i) :
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
      (xSquareBasicExponent C D i hi) = 0 := by
  rw [basicProductBasis_repr_delta_y_full_normal C D hclass]
  rw [yPowerBasicExponent_pascal_xSquare]
  simp [xSquareBasicExponent_ne_zero C D i hi]

theorem basicProductBasis_repr_y_lowerBinomial_at_xSquare
    (D : GammaFourCoordinates G) (k : Fin C.t)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
        (xSquareBasicExponent C D i hi) = 0 := by
  unfold lowerBinomial
  simp only [map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul]
  apply Finset.sum_eq_zero
  intro n hn
  have hnlt : n + 1 < C.e k := by
    have := Finset.mem_range.mp hn
    omega
  rw [basicProductBasis_repr_y_pow_at_xSquare C D k i hi hnlt]
  simp

theorem basicProductBasis_repr_y_full_at_xSquare
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) (i : Fin C.s) (hi : 3 ≤ C.d i) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ C.e k)
      (xSquareBasicExponent C D i hi) = 0 := by
  rw [delta_pow_eq_power_delta_sub_lower (C.y k) (by
    have := C.e_ge_two k
    omega)]
  rw [map_sub]
  change
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
        (xSquareBasicExponent C D i hi) -
      (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
          (xSquareBasicExponent C D i hi) = _
  rw [basicProductBasis_repr_delta_y_full_at_xSquare C D hclass,
    basicProductBasis_repr_y_lowerBinomial_at_xSquare]
  simp

theorem basicProductBasis_repr_delta_y_full_at_xPair
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) (i j : Fin C.s) (hij : i < j) :
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
      (xPairBasicExponent C D i j hij) = 0 := by
  rw [basicProductBasis_repr_delta_y_full_normal C D hclass]
  rw [yPowerBasicExponent_pascal_xPair]
  have hne : xPairBasicExponent C D i j hij ≠ zeroBasicExponent C D := by
    intro heq
    have hi := congrArg
      (fun a : BasicExponent C D => (a.xExp i).val) heq
    simp at hi
  simp [hne]

theorem basicProductBasis_repr_y_lowerBinomial_at_xPair
    (D : GammaFourCoordinates G) (k : Fin C.t)
    (i j : Fin C.s) (hij : i < j) :
    (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
        (xPairBasicExponent C D i j hij) = 0 := by
  unfold lowerBinomial
  simp only [map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul]
  apply Finset.sum_eq_zero
  intro n hn
  have hnlt : n + 1 < C.e k := by
    have := Finset.mem_range.mp hn
    omega
  rw [basicProductBasis_repr_y_pow_at_xPair C D k i j hij hnlt]
  simp

theorem basicProductBasis_repr_y_full_at_xPair
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) (i j : Fin C.s) (hij : i < j) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ C.e k)
      (xPairBasicExponent C D i j hij) = 0 := by
  rw [delta_pow_eq_power_delta_sub_lower (C.y k) (by
    have := C.e_ge_two k
    omega)]
  rw [map_sub]
  change
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
        (xPairBasicExponent C D i j hij) -
      (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
          (xPairBasicExponent C D i j hij) = _
  rw [basicProductBasis_repr_delta_y_full_at_xPair C D hclass,
    basicProductBasis_repr_y_lowerBinomial_at_xPair]
  simp

theorem basicProductBasis_repr_lowerBinomial_at_xLinear
    (D : GammaFourCoordinates G) (i : Fin C.s) :
    (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.x i)) (C.d i))
        (xLinearBasicExponent C D i) = (C.d i : ℤ) := by
  unfold lowerBinomial
  simp only [map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul]
  simp only [xLinearBasicExponent]
  rw [Finset.sum_eq_single 0]
  · rw [basicProductBasis_repr_x_pow C D i (by
      have := C.d_ge_two i
      omega)]
    simp
  · intro k hk hk0
    have hklt : k + 1 < C.d i := by
      have := Finset.mem_range.mp hk
      omega
    rw [basicProductBasis_repr_x_pow C D i hklt]
    simp [hk0]
  · intro hzero
    have : 0 < C.d i - 1 := by
      have := C.d_ge_two i
      omega
    exact (hzero (Finset.mem_range.mpr this)).elim

theorem basicProductBasis_repr_lowerBinomial_at_other_xLinear
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hji : j ≠ i) :
    (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.x i)) (C.d i))
        (xLinearBasicExponent C D j) = 0 := by
  unfold lowerBinomial
  simp only [map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul]
  apply Finset.sum_eq_zero
  intro n hn
  have hnlt : n + 1 < C.d i := by
    have := Finset.mem_range.mp hn
    omega
  rw [basicProductBasis_repr_x_pow_at_other_xLinear C D i j hji hnlt]
  simp

/-- E8, first pivot coordinate: the retained full X-power has coefficient
`-d_i` at the basic monomial `X_i`. -/
theorem basicProductBasis_repr_x_full_at_xLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) :
    (basicProductBasis C D).repr (delta G (C.x i) ^ C.d i)
      (xLinearBasicExponent C D i) = -(C.d i : ℤ) := by
  rw [delta_pow_eq_power_delta_sub_lower (C.x i) (by
    have := C.d_ge_two i
    omega)]
  rw [map_sub]
  change
    (basicProductBasis C D).repr (delta G (C.x i ^ C.d i))
        (xLinearBasicExponent C D i) -
      (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.x i)) (C.d i))
          (xLinearBasicExponent C D i) = _
  rw [basicProductBasis_repr_delta_x_full_at_xLinear C D hclass,
    basicProductBasis_repr_lowerBinomial_at_xLinear]
  simp

theorem basicProductBasis_repr_x_full_at_other_xLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) (hji : j ≠ i) :
    (basicProductBasis C D).repr (delta G (C.x i) ^ C.d i)
      (xLinearBasicExponent C D j) = 0 := by
  rw [delta_pow_eq_power_delta_sub_lower (C.x i) (by
    have := C.d_ge_two i
    omega)]
  rw [map_sub]
  change
    (basicProductBasis C D).repr (delta G (C.x i ^ C.d i))
        (xLinearBasicExponent C D j) -
      (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.x i)) (C.d i))
          (xLinearBasicExponent C D j) = _
  rw [basicProductBasis_repr_delta_x_full_at_xLinear_any C D hclass,
    basicProductBasis_repr_lowerBinomial_at_other_xLinear C D i j hji]
  simp

theorem basicProductBasis_repr_lowerBinomial_at_xSquare
    (D : GammaFourCoordinates G) (i : Fin C.s) (hi : 3 ≤ C.d i) :
    (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.x i)) (C.d i))
        (xSquareBasicExponent C D i hi) =
      ((C.d i).choose 2 : ℕ) := by
  unfold lowerBinomial
  simp only [map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul]
  simp only [xSquareBasicExponent]
  rw [Finset.sum_eq_single 1]
  · rw [basicProductBasis_repr_x_pow C D i (by omega)]
    simp
  · intro k hk hk1
    have hklt : k + 1 < C.d i := by
      have := Finset.mem_range.mp hk
      omega
    rw [basicProductBasis_repr_x_pow C D i hklt]
    simp [hk1]
  · intro hone
    have hmem : 1 ∈ Finset.range (C.d i - 1) := by
      rw [Finset.mem_range]
      omega
    exact (hone hmem).elim

/-- E8, second pivot coordinate. -/
theorem basicProductBasis_repr_x_full_at_xSquare
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    (basicProductBasis C D).repr (delta G (C.x i) ^ C.d i)
      (xSquareBasicExponent C D i hi) =
        -((C.d i).choose 2 : ℕ) := by
  rw [delta_pow_eq_power_delta_sub_lower (C.x i) (by omega)]
  rw [map_sub]
  change
    (basicProductBasis C D).repr (delta G (C.x i ^ C.d i))
        (xSquareBasicExponent C D i hi) -
      (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.x i)) (C.d i))
          (xSquareBasicExponent C D i hi) = _
  rw [basicProductBasis_repr_delta_x_full_at_xSquare C D hclass,
    basicProductBasis_repr_lowerBinomial_at_xSquare]
  simp

theorem yLinearBasicExponent_ne_xOnly (D : GammaFourCoordinates G)
    (i : Fin C.s) (k : Fin C.t) (h : Fin (C.d i)) :
    yLinearBasicExponent C D k ≠ xOnlyBasicExponent C D i h := by
  intro heq
  have hk := congrArg
    (fun a : BasicExponent C D => (a.yExp k).val) heq
  simp at hk

theorem basicProductBasis_repr_x_pow_at_yLinear
    (D : GammaFourCoordinates G) (i : Fin C.s) (k : Fin C.t)
    {n : ℕ} (hn : n < C.d i) :
    (basicProductBasis C D).repr (delta G (C.x i) ^ n)
      (yLinearBasicExponent C D k) = 0 := by
  rw [← basicProduct_xOnlyBasicExponent C D i ⟨n, hn⟩]
  rw [basicProductBasis_repr_basicProduct]
  simp [yLinearBasicExponent_ne_xOnly C D i k ⟨n, hn⟩]

theorem basicProductBasis_repr_lowerBinomial_at_yLinear
    (D : GammaFourCoordinates G) (i : Fin C.s) (k : Fin C.t) :
    (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.x i)) (C.d i))
        (yLinearBasicExponent C D k) = 0 := by
  unfold lowerBinomial
  simp only [map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul]
  apply Finset.sum_eq_zero
  intro n hn
  have hnlt : n + 1 < C.d i := by
    have := Finset.mem_range.mp hn
    omega
  rw [basicProductBasis_repr_x_pow_at_yLinear C D i k hnlt]
  simp

/-- E8, Y-coordinate of a retained full X-power. -/
theorem basicProductBasis_repr_x_full_at_yLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    (basicProductBasis C D).repr (delta G (C.x i) ^ C.d i)
      (yLinearBasicExponent C D k) = C.b i k := by
  rw [delta_pow_eq_power_delta_sub_lower (C.x i) (by
    have := C.d_ge_two i
    omega)]
  rw [map_sub]
  change
    (basicProductBasis C D).repr (delta G (C.x i ^ C.d i))
        (yLinearBasicExponent C D k) -
      (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.x i)) (C.d i))
          (yLinearBasicExponent C D k) = _
  rw [basicProductBasis_repr_delta_x_full_at_yLinear C D hclass,
    basicProductBasis_repr_lowerBinomial_at_yLinear]
  simp

theorem basicProductBasis_repr_y_lowerBinomial_at_yLinear
    (D : GammaFourCoordinates G) (k : Fin C.t) :
    (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
        (yLinearBasicExponent C D k) = (C.e k : ℤ) := by
  unfold lowerBinomial
  simp only [map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul, yLinearBasicExponent]
  rw [Finset.sum_eq_single 0]
  · rw [basicProductBasis_repr_y_pow C D k (by
      have := C.e_ge_two k
      omega)]
    simp
  · intro n hn hn0
    have hnlt : n + 1 < C.e k := by
      have := Finset.mem_range.mp hn
      omega
    rw [basicProductBasis_repr_y_pow C D k hnlt]
    simp [hn0]
  · intro hzero
    have hmem : 0 ∈ Finset.range (C.e k - 1) := by
      rw [Finset.mem_range]
      have := C.e_ge_two k
      omega
    exact (hzero hmem).elim

/-- E9: the only low coordinate of a retained full Y-power is `-e_k` at
`Y_k`. -/
theorem basicProductBasis_repr_y_full_at_yLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ C.e k)
      (yLinearBasicExponent C D k) = -(C.e k : ℤ) := by
  rw [delta_pow_eq_power_delta_sub_lower (C.y k) (by
    have := C.e_ge_two k
    omega)]
  rw [map_sub]
  change
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
        (yLinearBasicExponent C D k) -
      (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
          (yLinearBasicExponent C D k) = _
  rw [basicProductBasis_repr_delta_y_full_at_yLinear C D hclass,
    basicProductBasis_repr_y_lowerBinomial_at_yLinear]
  simp

theorem basicProductBasis_repr_delta_y_full_at_yLinear_any
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k l : Fin C.t) :
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
      (yLinearBasicExponent C D l) = 0 := by
  rw [basicProductBasis_repr_delta_y_full_normal C D hclass]
  rw [yPowerBasicExponent_pascal_yLinear_any]
  simp [yLinearBasicExponent_ne_zero C D l]

theorem basicProductBasis_repr_y_lowerBinomial_at_other_yLinear
    (D : GammaFourCoordinates G) (k l : Fin C.t) (hlk : l ≠ k) :
    (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
        (yLinearBasicExponent C D l) = 0 := by
  unfold lowerBinomial
  simp only [map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul]
  apply Finset.sum_eq_zero
  intro n hn
  have hnlt : n + 1 < C.e k := by
    have := Finset.mem_range.mp hn
    omega
  rw [basicProductBasis_repr_y_pow_at_other_yLinear C D k l hlk hnlt]
  simp

theorem basicProductBasis_repr_y_full_at_other_yLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (k l : Fin C.t) (hlk : l ≠ k) :
    (basicProductBasis C D).repr (delta G (C.y k) ^ C.e k)
      (yLinearBasicExponent C D l) = 0 := by
  rw [delta_pow_eq_power_delta_sub_lower (C.y k) (by
    have := C.e_ge_two k
    omega)]
  rw [map_sub]
  change
    (basicProductBasis C D).repr (delta G (C.y k ^ C.e k))
        (yLinearBasicExponent C D l) -
      (basicProductBasis C D).repr
        (lowerBinomial (delta G (C.y k)) (C.e k))
          (yLinearBasicExponent C D l) = _
  rw [basicProductBasis_repr_delta_y_full_at_yLinear_any C D hclass,
    basicProductBasis_repr_y_lowerBinomial_at_other_yLinear C D k l hlk]
  simp

/-- E10, ordinary diagonal case: when `X_i²` is basic, the scaled
quadratic vector has its evident coefficient `d_i`. -/
theorem basicProductBasis_repr_scaled_square_at_xSquare
    (D : GammaFourCoordinates G) (i : Fin C.s) (hi : 3 ≤ C.d i) :
    (basicProductBasis C D).repr
        ((C.d i : ℤ) • (delta G (C.x i) ^ 2))
        (xSquareBasicExponent C D i hi) = C.d i := by
  rw [map_zsmul]
  change (C.d i : ℤ) *
    (basicProductBasis C D).repr (delta G (C.x i) ^ 2)
      (xSquareBasicExponent C D i hi) = _
  rw [← basicProduct_xSquareBasicExponent C D i hi,
    basicProductBasis_repr_basicProduct]
  simp

/-- E10, exceptional diagonal X-coordinate for `d_i = 2`. -/
theorem basicProductBasis_repr_scaled_square_two_at_xLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (hi : C.d i = 2) :
    (basicProductBasis C D).repr
        ((C.d i : ℤ) • (delta G (C.x i) ^ 2))
        (xLinearBasicExponent C D i) = -4 := by
  rw [map_zsmul]
  change (C.d i : ℤ) *
    (basicProductBasis C D).repr (delta G (C.x i) ^ 2)
      (xLinearBasicExponent C D i) = _
  have hcoord := basicProductBasis_repr_x_full_at_xLinear C D hclass i
  rw [hi] at hcoord ⊢
  rw [hcoord]
  norm_num

/-- E10, exceptional diagonal Y-coordinate for `d_i = 2`. -/
theorem basicProductBasis_repr_scaled_square_two_at_yLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (hi : C.d i = 2) (k : Fin C.t) :
    (basicProductBasis C D).repr
        ((C.d i : ℤ) • (delta G (C.x i) ^ 2))
        (yLinearBasicExponent C D k) = 2 * C.b i k := by
  rw [map_zsmul]
  change (C.d i : ℤ) *
    (basicProductBasis C D).repr (delta G (C.x i) ^ 2)
      (yLinearBasicExponent C D k) = _
  have hcoord := basicProductBasis_repr_x_full_at_yLinear C D hclass i k
  rw [hi] at hcoord ⊢
  rw [hcoord]
  norm_num

/-- E11, off-diagonal pivot coordinate. -/
theorem basicProductBasis_repr_scaled_pair_at_pair
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hij : i < j) :
    (basicProductBasis C D).repr
        ((C.d i : ℤ) • (delta G (C.x i) * delta G (C.x j)))
        (xPairBasicExponent C D i j hij) = C.d i := by
  rw [map_zsmul]
  change (C.d i : ℤ) *
    (basicProductBasis C D).repr
      (delta G (C.x i) * delta G (C.x j))
      (xPairBasicExponent C D i j hij) = _
  rw [← basicProduct_xPairBasicExponent C D i j hij,
    basicProductBasis_repr_basicProduct]
  simp

@[simp]
theorem basicWeight_xLinearBasicExponent (D : GammaFourCoordinates G)
    (i : Fin C.s) :
    basicWeight C D (xLinearBasicExponent C D i) = 1 := by
  classical
  simp only [basicWeight, xLinearBasicExponent, xOnlyBasicExponent,
    zeroBasicExponent_yExp, zeroBasicExponent_zExp,
    zeroBasicExponent_centralExp, Finset.sum_const_zero, mul_zero,
    add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

@[simp]
theorem basicWeight_xSquareBasicExponent (D : GammaFourCoordinates G)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    basicWeight C D (xSquareBasicExponent C D i hi) = 2 := by
  classical
  simp only [basicWeight, xSquareBasicExponent, xOnlyBasicExponent,
    zeroBasicExponent_yExp, zeroBasicExponent_zExp,
    zeroBasicExponent_centralExp, Finset.sum_const_zero, mul_zero,
    add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

@[simp]
theorem basicWeight_xPairBasicExponent (D : GammaFourCoordinates G)
    (i j : Fin C.s) (hij : i < j) :
    basicWeight C D (xPairBasicExponent C D i j hij) = 2 := by
  classical
  simp only [basicWeight, xPairBasicExponent, zeroBasicExponent_yExp,
    zeroBasicExponent_zExp, zeroBasicExponent_centralExp,
    Finset.sum_const_zero, mul_zero, add_zero]
  calc
    (∑ l, (if hli : l = i then
        Fin.cast (congrArg C.d hli.symm) ⟨1, C.d_ge_two i⟩
      else if hlj : l = j then
        Fin.cast (congrArg C.d hlj.symm) ⟨1, C.d_ge_two j⟩
      else ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (C.d_ge_two l)⟩).val) =
        ∑ l, ((if l = i then 1 else 0) + (if l = j then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro l _
          by_cases hli : l = i
          · subst l
            simp [ne_of_lt hij]
          · by_cases hlj : l = j
            · subst l
              simp [hli]
            · simp [hli, hlj]
    _ = 2 := by
      rw [Finset.sum_add_distrib]
      simp

@[simp]
theorem basicWeight_yLinearBasicExponent (D : GammaFourCoordinates G)
    (k : Fin C.t) :
    basicWeight C D (yLinearBasicExponent C D k) = 2 := by
  classical
  simp only [basicWeight, yLinearBasicExponent, yOnlyBasicExponent,
    zeroBasicExponent_xExp, zeroBasicExponent_zExp,
    zeroBasicExponent_centralExp, Finset.sum_const_zero, zero_add,
    mul_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    simp [hlk]
  · simp

theorem basicProductBasis_repr_scaled_square_at_xLinear_of_three
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hi : 3 ≤ C.d i) :
    (basicProductBasis C D).repr
        ((C.d i : ℤ) • (delta G (C.x i) ^ 2))
        (xLinearBasicExponent C D j) = 0 := by
  rw [map_zsmul]
  change (C.d i : ℤ) *
    (basicProductBasis C D).repr (delta G (C.x i) ^ 2)
      (xLinearBasicExponent C D j) = _
  rw [← basicProduct_xSquareBasicExponent C D i hi,
    basicProductBasis_repr_basicProduct]
  rw [if_neg]
  · simp
  · intro heq
    have hw := congrArg (basicWeight C D) heq
    simp at hw

theorem basicProductBasis_repr_scaled_pair_at_xLinear
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hij : i < j)
    (l : Fin C.s) :
    (basicProductBasis C D).repr
        ((C.d i : ℤ) • (delta G (C.x i) * delta G (C.x j)))
        (xLinearBasicExponent C D l) = 0 := by
  rw [map_zsmul]
  change (C.d i : ℤ) *
    (basicProductBasis C D).repr
      (delta G (C.x i) * delta G (C.x j))
      (xLinearBasicExponent C D l) = _
  rw [← basicProduct_xPairBasicExponent C D i j hij,
    basicProductBasis_repr_basicProduct]
  rw [if_neg]
  · simp
  · intro heq
    have hw := congrArg (basicWeight C D) heq
    simp at hw

theorem xSquareBasicExponent_ne_xPair
    (D : GammaFourCoordinates G) (l : Fin C.s) (hl : 3 ≤ C.d l)
    (i j : Fin C.s) (hij : i < j) :
    xSquareBasicExponent C D l hl ≠ xPairBasicExponent C D i j hij := by
  intro heq
  have hi := congrArg
    (fun a : BasicExponent C D => (a.xExp i).val) heq
  by_cases hil : i = l
  · subst l
    simp [xSquareBasicExponent, xOnlyBasicExponent] at hi
  · simp [xSquareBasicExponent, xOnlyBasicExponent, hil] at hi

theorem xSquareBasicExponent_ne_xSquare_of_ne
    (D : GammaFourCoordinates G) (i j : Fin C.s)
    (hi : 3 ≤ C.d i) (hj : 3 ≤ C.d j) (hij : i ≠ j) :
    xSquareBasicExponent C D i hi ≠ xSquareBasicExponent C D j hj := by
  intro heq
  have hi' := congrArg
    (fun a : BasicExponent C D => (a.xExp i).val) heq
  simp [xSquareBasicExponent, xOnlyBasicExponent, hij] at hi'

theorem basicProductBasis_repr_scaled_pair_at_xSquare
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hij : i < j)
    (l : Fin C.s) (hl : 3 ≤ C.d l) :
    (basicProductBasis C D).repr
        ((C.d i : ℤ) • (delta G (C.x i) * delta G (C.x j)))
        (xSquareBasicExponent C D l hl) = 0 := by
  rw [map_zsmul]
  change (C.d i : ℤ) *
    (basicProductBasis C D).repr
      (delta G (C.x i) * delta G (C.x j))
      (xSquareBasicExponent C D l hl) = _
  rw [← basicProduct_xPairBasicExponent C D i j hij,
    basicProductBasis_repr_basicProduct]
  rw [if_neg (xSquareBasicExponent_ne_xPair C D l hl i j hij)]
  simp

theorem basicProductBasis_repr_scaled_square_at_other_xSquare
    (D : GammaFourCoordinates G) (i j : Fin C.s)
    (hi : 3 ≤ C.d i) (hj : 3 ≤ C.d j) (hji : j ≠ i) :
    (basicProductBasis C D).repr
        ((C.d i : ℤ) • (delta G (C.x i) ^ 2))
        (xSquareBasicExponent C D j hj) = 0 := by
  rw [map_zsmul]
  change (C.d i : ℤ) *
    (basicProductBasis C D).repr (delta G (C.x i) ^ 2)
      (xSquareBasicExponent C D j hj) = _
  rw [← basicProduct_xSquareBasicExponent C D i hi,
    basicProductBasis_repr_basicProduct]
  rw [if_neg]
  · simp
  · exact xSquareBasicExponent_ne_xSquare_of_ne C D j i hj hi hji

theorem basicProductBasis_repr_scaled_square_two_at_other_xLinear
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) (hdi : C.d i = 2) (hji : j ≠ i) :
    (basicProductBasis C D).repr
        ((C.d i : ℤ) • (delta G (C.x i) ^ 2))
        (xLinearBasicExponent C D j) = 0 := by
  rw [map_zsmul]
  change (C.d i : ℤ) *
    (basicProductBasis C D).repr (delta G (C.x i) ^ 2)
      (xLinearBasicExponent C D j) = _
  have hcoord :=
    basicProductBasis_repr_x_full_at_other_xLinear C D hclass i j hji
  rw [hdi] at hcoord
  rw [hcoord]
  simp

theorem basicProductBasis_repr_scaledQuadratic_at_xLinear_of_target_three
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (p : OrderedXPair C) (l : Fin C.s) (hl : 3 ≤ C.d l) :
    (basicProductBasis C D).repr (scaledQuadraticValue C p)
      (xLinearBasicExponent C D l) = 0 := by
  rcases lt_or_eq_of_le p.2 with hp | hp
  · simpa [scaledQuadraticValue] using
      basicProductBasis_repr_scaled_pair_at_xLinear C D p.1.1 p.1.2 hp l
  · by_cases hil : p.1.1 = l
    · subst l
      simpa [scaledQuadraticValue, hp, pow_two] using
        basicProductBasis_repr_scaled_square_at_xLinear_of_three
          C D p.1.1 p.1.1 hl
    · by_cases hd : C.d p.1.1 = 2
      · simpa [scaledQuadraticValue, hp, pow_two] using
          basicProductBasis_repr_scaled_square_two_at_other_xLinear
            C D hclass p.1.1 l hd (fun h => hil h.symm)
      · have hd3 : 3 ≤ C.d p.1.1 := by
          have := C.d_ge_two p.1.1
          omega
        simpa [scaledQuadraticValue, hp, pow_two] using
          basicProductBasis_repr_scaled_square_at_xLinear_of_three
            C D p.1.1 l hd3

/-- E11 for every low basic monomial at once: a high basic product has zero
coordinate at any basic exponent of weight below three. -/
theorem basicProductBasis_repr_high_at_low (D : GammaFourCoordinates G)
    (a b : BasicExponent C D) (ha : 3 ≤ basicWeight C D a)
    (hb : basicWeight C D b < 3) :
    (basicProductBasis C D).repr (basicProduct C D a) b = 0 := by
  rw [basicProductBasis_repr_basicProduct]
  rw [if_neg]
  intro hba
  subst b
  omega

/-- A basic-product coefficient as an actual integer linear functional. -/
noncomputable def basicProductCoordinate (D : GammaFourCoordinates G)
    (a : BasicExponent C D) : ZG G →ₗ[ℤ] ℤ :=
  (Finsupp.lapply a).comp (basicProductBasis C D).repr.toLinearMap

@[simp]
theorem basicProductCoordinate_apply (D : GammaFourCoordinates G)
    (a : BasicExponent C D) (z : ZG G) :
    basicProductCoordinate C D a z = (basicProductBasis C D).repr z a :=
  rfl

/-- A coefficient-wise linear combination of the four proposed families.
Keeping the four sums separate makes the pivot proof mirror E12--E15. -/
noncomputable def proposedI3Combination (D : GammaFourCoordinates G)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ) :
    ZG G :=
  (∑ i, rX i • delta G (C.x i.1) ^ C.d i.1) +
  (∑ k, rY k • delta G (C.y k) ^ C.e k) +
  (∑ p, rQ p • scaledQuadraticValue C p) +
  (∑ a, rH a • basicProduct C D a.1)

/-- E12, the retained-X half: its `X_i` coordinate is an isolated nonzero
integer pivot. -/
theorem retainedX_coefficient_eq_zero_of_xLinearCoordinate
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (i : {i : Fin C.s // 3 ≤ C.d i})
    (hcoordinate :
      (basicProductBasis C D).repr
          (proposedI3Combination C D rX rY rQ rH)
          (xLinearBasicExponent C D i.1) = 0) :
    rX i = 0 := by
  let coord := basicProductCoordinate C D (xLinearBasicExponent C D i.1)
  have hcoord : coord (proposedI3Combination C D rX rY rQ rH) = 0 :=
    hcoordinate
  have hx :
      (∑ j, rX j * coord (delta G (C.x j.1) ^ C.d j.1)) =
        rX i * (-(C.d i.1 : ℤ)) := by
    rw [Finset.sum_eq_single i]
    · simp only [coord, basicProductCoordinate_apply]
      rw [basicProductBasis_repr_x_full_at_xLinear C D hclass]
    · intro j _ hji
      have hval : i.1 ≠ j.1 := by
        intro h
        apply hji
        exact Subtype.ext h.symm
      simp only [coord, basicProductCoordinate_apply]
      rw [basicProductBasis_repr_x_full_at_other_xLinear
        C D hclass j.1 i.1 hval]
      simp
    · simp
  have hy :
      (∑ k, rY k * coord (delta G (C.y k) ^ C.e k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_y_full_at_xLinear C D hclass]
    simp
  have hq :
      (∑ p, rQ p * coord (scaledQuadraticValue C p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_scaledQuadratic_at_xLinear_of_target_three
      C D hclass p i.1 i.2]
    simp
  have hh :
      (∑ a, rH a * coord (basicProduct C D a.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_high_at_low C D a.1
      (xLinearBasicExponent C D i.1) a.2 (by simp)]
    simp
  simp only [proposedI3Combination, map_add, map_sum, map_zsmul,
    smul_eq_mul] at hcoord
  rw [hx, hy, hq, hh] at hcoord
  simp only [add_zero] at hcoord
  have hdne : (C.d i.1 : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2)
      (C.d_ge_two i.1)))
  rcases mul_eq_zero.mp hcoord with hr | hd
  · exact hr
  · exact (hdne (neg_eq_zero.mp hd)).elim

/-- E12, the retained-X half: its `X_i` coordinate is an isolated nonzero
integer pivot. -/
theorem retainedX_coefficient_eq_zero_of_proposedI3Combination
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hsum : proposedI3Combination C D rX rY rQ rH = 0)
    (i : {i : Fin C.s // 3 ≤ C.d i}) :
    rX i = 0 := by
  apply retainedX_coefficient_eq_zero_of_xLinearCoordinate
    C D hclass rX rY rQ rH i
  rw [hsum]
  simp

theorem basicProductBasis_repr_scaledQuadratic_at_xLinear_eq_zero_of_ne_diag
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (hdi : C.d i = 2) (p : OrderedXPair C)
    (hpne : p ≠ diagonalOrderedXPair C i) :
    (basicProductBasis C D).repr (scaledQuadraticValue C p)
      (xLinearBasicExponent C D i) = 0 := by
  rcases lt_or_eq_of_le p.2 with hp | hp
  · simpa [scaledQuadraticValue] using
      basicProductBasis_repr_scaled_pair_at_xLinear C D p.1.1 p.1.2 hp i
  · have hsource : p.1.1 ≠ i := by
      intro h
      apply hpne
      apply Subtype.ext
      apply Prod.ext
      · exact h
      · exact hp.symm.trans h
    by_cases hd : C.d p.1.1 = 2
    · simpa [scaledQuadraticValue, hp, pow_two] using
        basicProductBasis_repr_scaled_square_two_at_other_xLinear
          C D hclass p.1.1 i hd (fun h => hsource h.symm)
    · have hd3 : 3 ≤ C.d p.1.1 := by
        have := C.d_ge_two p.1.1
        omega
      simpa [scaledQuadraticValue, hp, pow_two] using
        basicProductBasis_repr_scaled_square_at_xLinear_of_three
          C D p.1.1 i hd3

/-- E12, exceptional diagonal half: if `d_i = 2`, the `X_i` coordinate
isolates the coefficient of the scaled square with pivot `-4`. -/
theorem diagonalTwo_coefficient_eq_zero_of_xLinearCoordinate
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (i : Fin C.s) (hdi : C.d i = 2)
    (hcoordinate :
      (basicProductBasis C D).repr
          (proposedI3Combination C D rX rY rQ rH)
          (xLinearBasicExponent C D i) = 0) :
    rQ (diagonalOrderedXPair C i) = 0 := by
  let coord := basicProductCoordinate C D (xLinearBasicExponent C D i)
  have hcoord : coord (proposedI3Combination C D rX rY rQ rH) = 0 :=
    hcoordinate
  have hx :
      (∑ j, rX j * coord (delta G (C.x j.1) ^ C.d j.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hji : i ≠ j.1 := by
      intro heq
      have hj := j.2
      rw [← heq, hdi] at hj
      omega
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_x_full_at_other_xLinear
      C D hclass j.1 i hji]
    simp
  have hy :
      (∑ k, rY k * coord (delta G (C.y k) ^ C.e k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_y_full_at_xLinear C D hclass]
    simp
  have hq :
      (∑ p, rQ p * coord (scaledQuadraticValue C p)) =
        rQ (diagonalOrderedXPair C i) * (-4) := by
    rw [Finset.sum_eq_single (diagonalOrderedXPair C i)]
    · simp only [coord, basicProductCoordinate_apply]
      simpa [scaledQuadraticValue, diagonalOrderedXPair, pow_two] using
        congrArg (fun z : ℤ => rQ (diagonalOrderedXPair C i) * z)
          (basicProductBasis_repr_scaled_square_two_at_xLinear
            C D hclass i hdi)
    · intro p _ hp
      simp only [coord, basicProductCoordinate_apply]
      rw [basicProductBasis_repr_scaledQuadratic_at_xLinear_eq_zero_of_ne_diag
        C D hclass i hdi p hp]
      simp
    · simp
  have hh :
      (∑ a, rH a * coord (basicProduct C D a.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_high_at_low C D a.1
      (xLinearBasicExponent C D i) a.2 (by simp)]
    simp
  simp only [proposedI3Combination, map_add, map_sum, map_zsmul,
    smul_eq_mul] at hcoord
  rw [hx, hy, hq, hh] at hcoord
  simp only [zero_add, add_zero] at hcoord
  rcases mul_eq_zero.mp hcoord with hr | hfour
  · exact hr
  · norm_num at hfour

/-- E12, exceptional diagonal half: if `d_i = 2`, the `X_i` coordinate
isolates the coefficient of the scaled square with pivot `-4`. -/
theorem diagonalTwo_coefficient_eq_zero_of_proposedI3Combination
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hsum : proposedI3Combination C D rX rY rQ rH = 0)
    (i : Fin C.s) (hdi : C.d i = 2) :
    rQ (diagonalOrderedXPair C i) = 0 := by
  apply diagonalTwo_coefficient_eq_zero_of_xLinearCoordinate
    C D hclass rX rY rQ rH i hdi
  rw [hsum]
  simp

/-- E13, diagonal case with `d_i ≥ 3`: after the E12 coefficients have
vanished, the `X_i²` coordinate isolates the scaled square. -/
theorem diagonalThree_coefficient_eq_zero_of_xSquareCoordinate
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hrX : ∀ i, rX i = 0)
    (hQtwo : ∀ i, C.d i = 2 → rQ (diagonalOrderedXPair C i) = 0)
    (i : Fin C.s) (hi : 3 ≤ C.d i)
    (hcoordinate :
      (basicProductBasis C D).repr
          (proposedI3Combination C D rX rY rQ rH)
          (xSquareBasicExponent C D i hi) = 0) :
    rQ (diagonalOrderedXPair C i) = 0 := by
  let coord := basicProductCoordinate C D (xSquareBasicExponent C D i hi)
  have hcoord : coord (proposedI3Combination C D rX rY rQ rH) = 0 :=
    hcoordinate
  have hx :
      (∑ j, rX j * coord (delta G (C.x j.1) ^ C.d j.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hrX j]
    simp
  have hy :
      (∑ k, rY k * coord (delta G (C.y k) ^ C.e k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_y_full_at_xSquare C D hclass k i hi]
    simp
  have hq :
      (∑ p, rQ p * coord (scaledQuadraticValue C p)) =
        rQ (diagonalOrderedXPair C i) * C.d i := by
    rw [Finset.sum_eq_single (diagonalOrderedXPair C i)]
    · simp only [coord, basicProductCoordinate_apply]
      simpa [scaledQuadraticValue, diagonalOrderedXPair, pow_two] using
        congrArg (fun z : ℤ => rQ (diagonalOrderedXPair C i) * z)
          (basicProductBasis_repr_scaled_square_at_xSquare C D i hi)
    · intro p _ hpne
      rcases lt_or_eq_of_le p.2 with hp | hp
      · simp only [coord, basicProductCoordinate_apply]
        rw [show scaledQuadraticValue C p =
            (C.d p.1.1 : ℤ) •
              (delta G (C.x p.1.1) * delta G (C.x p.1.2)) by rfl]
        rw [basicProductBasis_repr_scaled_pair_at_xSquare
          C D p.1.1 p.1.2 hp i hi]
        simp
      · have hsource : p.1.1 ≠ i := by
          intro h
          apply hpne
          apply Subtype.ext
          apply Prod.ext
          · exact h
          · exact hp.symm.trans h
        by_cases hd : C.d p.1.1 = 2
        · have peq : p = diagonalOrderedXPair C p.1.1 := by
            apply Subtype.ext
            apply Prod.ext
            · rfl
            · exact hp.symm
          rw [peq, hQtwo p.1.1 hd]
          simp
        · have hp3 : 3 ≤ C.d p.1.1 := by
            have := C.d_ge_two p.1.1
            omega
          simp only [coord, basicProductCoordinate_apply]
          simpa [scaledQuadraticValue, hp, pow_two] using
            congrArg (fun z : ℤ => rQ p * z)
              (basicProductBasis_repr_scaled_square_at_other_xSquare
                C D p.1.1 i hp3 hi (fun h => hsource h.symm))
    · simp
  have hh :
      (∑ a, rH a * coord (basicProduct C D a.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_high_at_low C D a.1
      (xSquareBasicExponent C D i hi) a.2 (by simp)]
    simp
  simp only [proposedI3Combination, map_add, map_sum, map_zsmul,
    smul_eq_mul] at hcoord
  rw [hx, hy, hq, hh] at hcoord
  simp only [zero_add, add_zero] at hcoord
  have hdne : (C.d i : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_two hi))
  exact (mul_eq_zero.mp hcoord).resolve_right hdne

/-- E13, diagonal case with `d_i ≥ 3`: after the E12 coefficients have
vanished, the `X_i²` coordinate isolates the scaled square. -/
theorem diagonalThree_coefficient_eq_zero_of_proposedI3Combination
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hsum : proposedI3Combination C D rX rY rQ rH = 0)
    (hrX : ∀ i, rX i = 0)
    (hQtwo : ∀ i, C.d i = 2 → rQ (diagonalOrderedXPair C i) = 0)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    rQ (diagonalOrderedXPair C i) = 0 := by
  apply diagonalThree_coefficient_eq_zero_of_xSquareCoordinate
    C D hclass rX rY rQ rH hrX hQtwo i hi
  rw [hsum]
  simp

/-- E13, off-diagonal case: after the diagonal coefficients vanish, the
`X_i X_j` coordinate isolates its scaled quadratic coefficient. -/
theorem offDiagonal_coefficient_eq_zero_of_xPairCoordinate
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hrX : ∀ i, rX i = 0)
    (hQdiag : ∀ i, rQ (diagonalOrderedXPair C i) = 0)
    (i j : Fin C.s) (hij : i < j)
    (hcoordinate :
      (basicProductBasis C D).repr
          (proposedI3Combination C D rX rY rQ rH)
          (xPairBasicExponent C D i j hij) = 0) :
    rQ ⟨(i, j), hij.le⟩ = 0 := by
  let p0 : OrderedXPair C := ⟨(i, j), hij.le⟩
  let coord := basicProductCoordinate C D (xPairBasicExponent C D i j hij)
  have hcoord : coord (proposedI3Combination C D rX rY rQ rH) = 0 :=
    hcoordinate
  have hx :
      (∑ l, rX l * coord (delta G (C.x l.1) ^ C.d l.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    rw [hrX l]
    simp
  have hy :
      (∑ k, rY k * coord (delta G (C.y k) ^ C.e k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_y_full_at_xPair C D hclass k i j hij]
    simp
  have hq :
      (∑ p, rQ p * coord (scaledQuadraticValue C p)) =
        rQ p0 * C.d i := by
    rw [Finset.sum_eq_single p0]
    · simp only [coord, basicProductCoordinate_apply, p0]
      simpa [scaledQuadraticValue] using
        congrArg (fun z : ℤ => rQ ⟨(i, j), hij.le⟩ * z)
          (basicProductBasis_repr_scaled_pair_at_pair C D i j hij)
    · intro p _ hpne
      rcases lt_or_eq_of_le p.2 with hp | hp
      · simp only [coord, basicProductCoordinate_apply]
        rw [show scaledQuadraticValue C p =
            (C.d p.1.1 : ℤ) •
              (delta G (C.x p.1.1) * delta G (C.x p.1.2)) by rfl]
        rw [map_zsmul]
        change rQ p * ((C.d p.1.1 : ℤ) *
          (basicProductBasis C D).repr
            (delta G (C.x p.1.1) * delta G (C.x p.1.2))
            (xPairBasicExponent C D i j hij)) = 0
        rw [← basicProduct_xPairBasicExponent C D p.1.1 p.1.2 hp,
          basicProductBasis_repr_basicProduct]
        rw [if_neg]
        · simp
        · intro heq
          have hend := xPairBasicExponent_injective C D heq
          apply hpne
          apply Subtype.ext
          exact Prod.ext hend.1.symm hend.2.symm
      · have peq : p = diagonalOrderedXPair C p.1.1 := by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact hp.symm
        rw [peq, hQdiag]
        simp
    · simp
  have hh :
      (∑ a, rH a * coord (basicProduct C D a.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_high_at_low C D a.1
      (xPairBasicExponent C D i j hij) a.2 (by simp)]
    simp
  simp only [proposedI3Combination, map_add, map_sum, map_zsmul,
    smul_eq_mul] at hcoord
  rw [hx, hy, hq, hh] at hcoord
  simp only [zero_add, add_zero] at hcoord
  have hdne : (C.d i : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2)
      (C.d_ge_two i)))
  exact (mul_eq_zero.mp hcoord).resolve_right hdne

/-- E13, off-diagonal case: after the diagonal coefficients vanish, the
`X_i X_j` coordinate isolates its scaled quadratic coefficient. -/
theorem offDiagonal_coefficient_eq_zero_of_proposedI3Combination
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hsum : proposedI3Combination C D rX rY rQ rH = 0)
    (hrX : ∀ i, rX i = 0)
    (hQdiag : ∀ i, rQ (diagonalOrderedXPair C i) = 0)
    (i j : Fin C.s) (hij : i < j) :
    rQ ⟨(i, j), hij.le⟩ = 0 := by
  apply offDiagonal_coefficient_eq_zero_of_xPairCoordinate
    C D hclass rX rY rQ rH hrX hQdiag i j hij
  rw [hsum]
  simp

/-- E14: after all X-related coefficients vanish, the `Y_k` coordinate
isolates the retained full Y-power coefficient. -/
theorem retainedY_coefficient_eq_zero_of_proposedI3Combination
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hsum : proposedI3Combination C D rX rY rQ rH = 0)
    (hrX : ∀ i, rX i = 0) (hrQ : ∀ p, rQ p = 0)
    (k : Fin C.t) :
    rY k = 0 := by
  let coord := basicProductCoordinate C D (yLinearBasicExponent C D k)
  have hcoord : coord (proposedI3Combination C D rX rY rQ rH) = 0 := by
    rw [hsum]
    simp
  have hx :
      (∑ i, rX i * coord (delta G (C.x i.1) ^ C.d i.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hrX i]
    simp
  have hy :
      (∑ l, rY l * coord (delta G (C.y l) ^ C.e l)) =
        rY k * (-(C.e k : ℤ)) := by
    rw [Finset.sum_eq_single k]
    · simp only [coord, basicProductCoordinate_apply]
      rw [basicProductBasis_repr_y_full_at_yLinear C D hclass]
    · intro l _ hlk
      simp only [coord, basicProductCoordinate_apply]
      rw [basicProductBasis_repr_y_full_at_other_yLinear
        C D hclass l k (fun h => hlk h.symm)]
      simp
    · simp
  have hq :
      (∑ p, rQ p * coord (scaledQuadraticValue C p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [hrQ p]
    simp
  have hh :
      (∑ a, rH a * coord (basicProduct C D a.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_high_at_low C D a.1
      (yLinearBasicExponent C D k) a.2 (by simp)]
    simp
  simp only [proposedI3Combination, map_add, map_sum, map_zsmul,
    smul_eq_mul] at hcoord
  rw [hx, hy, hq, hh] at hcoord
  simp only [zero_add, add_zero] at hcoord
  have hene : (C.e k : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2)
      (C.e_ge_two k)))
  rcases mul_eq_zero.mp hcoord with hr | he
  · exact hr
  · exact (hene (neg_eq_zero.mp he)).elim

/-- E15: after all low-family coefficients vanish, the ordinary
basic-product basis isolates each remaining high coefficient. -/
theorem high_coefficient_eq_zero_of_proposedI3Combination
    (D : GammaFourCoordinates G)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hsum : proposedI3Combination C D rX rY rQ rH = 0)
    (hrX : ∀ i, rX i = 0) (hrY : ∀ k, rY k = 0)
    (hrQ : ∀ p, rQ p = 0)
    (a : {a : BasicExponent C D // 3 ≤ basicWeight C D a}) :
    rH a = 0 := by
  let coord := basicProductCoordinate C D a.1
  have hcoord : coord (proposedI3Combination C D rX rY rQ rH) = 0 := by
    rw [hsum]
    simp
  have hx :
      (∑ i, rX i * coord (delta G (C.x i.1) ^ C.d i.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hrX i]
    simp
  have hy :
      (∑ k, rY k * coord (delta G (C.y k) ^ C.e k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hrY k]
    simp
  have hq :
      (∑ p, rQ p * coord (scaledQuadraticValue C p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [hrQ p]
    simp
  have hh :
      (∑ b, rH b * coord (basicProduct C D b.1)) = rH a := by
    rw [Finset.sum_eq_single a]
    · simp only [coord, basicProductCoordinate_apply]
      rw [basicProductBasis_repr_basicProduct]
      simp
    · intro b _ hba
      simp only [coord, basicProductCoordinate_apply]
      rw [basicProductBasis_repr_basicProduct]
      have hval : a.1 ≠ b.1 := by
        intro h
        apply hba
        exact Subtype.ext h.symm
      simp [hval]
    · simp
  simp only [proposedI3Combination, map_add, map_sum, map_zsmul,
    smul_eq_mul] at hcoord
  rw [hx, hy, hq, hh] at hcoord
  simpa using hcoord

/-- E12--E15 assembled: every zero combination of the four proposed
families has all coefficients zero. -/
theorem proposedI3Combination_coefficients_eq_zero
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hsum : proposedI3Combination C D rX rY rQ rH = 0) :
    (∀ i, rX i = 0) ∧ (∀ k, rY k = 0) ∧
      (∀ p, rQ p = 0) ∧ ∀ a, rH a = 0 := by
  have hrX : ∀ i, rX i = 0 := fun i =>
    retainedX_coefficient_eq_zero_of_proposedI3Combination
      C D hclass rX rY rQ rH hsum i
  have hQtwo : ∀ i, C.d i = 2 →
      rQ (diagonalOrderedXPair C i) = 0 := fun i hi =>
    diagonalTwo_coefficient_eq_zero_of_proposedI3Combination
      C D hclass rX rY rQ rH hsum i hi
  have hQdiag : ∀ i, rQ (diagonalOrderedXPair C i) = 0 := by
    intro i
    by_cases hi : C.d i = 2
    · exact hQtwo i hi
    · have hi3 : 3 ≤ C.d i := by
        have := C.d_ge_two i
        omega
      exact diagonalThree_coefficient_eq_zero_of_proposedI3Combination
        C D hclass rX rY rQ rH hsum hrX hQtwo i hi3
  have hrQ : ∀ p, rQ p = 0 := by
    intro p
    rcases lt_or_eq_of_le p.2 with hp | hp
    · simpa using offDiagonal_coefficient_eq_zero_of_proposedI3Combination
        C D hclass rX rY rQ rH hsum hrX hQdiag p.1.1 p.1.2 hp
    · have peq : p = diagonalOrderedXPair C p.1.1 := by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact hp.symm
      rw [peq]
      exact hQdiag p.1.1
  have hrY : ∀ k, rY k = 0 := fun k =>
    retainedY_coefficient_eq_zero_of_proposedI3Combination
      C D hclass rX rY rQ rH hsum hrX hrQ k
  have hrH : ∀ a, rH a = 0 := fun a =>
    high_coefficient_eq_zero_of_proposedI3Combination
      C D rX rY rQ rH hsum hrX hrY hrQ a
  exact ⟨hrX, hrY, hrQ, hrH⟩

/-- E15, independence half of the proposed `I³` basis theorem. -/
theorem i3GeneratorValue_linearIndependent
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥) :
    LinearIndependent ℤ (i3GeneratorValue C D) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  let rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ :=
    fun i => g (Sum.inl i)
  let rY : Fin C.t → ℤ := fun k => g (Sum.inr (Sum.inl k))
  let rQ : OrderedXPair C → ℤ :=
    fun p => g (Sum.inr (Sum.inr (Sum.inl p)))
  let rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ :=
    fun a => g (Sum.inr (Sum.inr (Sum.inr a)))
  have hsum : proposedI3Combination C D rX rY rQ rH = 0 := by
    simpa [proposedI3Combination, i3GeneratorValue, rX, rY, rQ, rH,
      Fintype.sum_sum_type, add_assoc] using hg
  have hz := proposedI3Combination_coefficients_eq_zero
    C D hclass rX rY rQ rH hsum
  rcases u with i | k | p | a
  · exact hz.1 i
  · exact hz.2.1 k
  · exact hz.2.2.1 p
  · exact hz.2.2.2 a

/-- E2: Tahara's scaled quadratic vector belongs to `I³`.  This proof uses
only the integral full-power identity and the structural fact
`x_i ^ d_i ∈ gamma₂`; it performs no division by `d_i`. -/
theorem scaled_quadratic_mem_AugPow_three (i j : Fin C.s) :
    (C.d i : ℤ) • (delta G (C.x i) * delta G (C.x j)) ∈ AugPow G 3 := by
  have hdi : 2 ≤ C.d i := C.d_ge_two i
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.x i) hdi
  have hpowerDelta : delta G (C.x i ^ C.d i) ∈ AugPow G 2 :=
    delta_gamma_mem 2 (C.x_power_mem i)
  have hxj : delta G (C.x j) ∈ AugPow G 1 := delta_mem_AugPow_one G (C.x j)
  have hfirst : delta G (C.x i ^ C.d i) * delta G (C.x j) ∈ AugPow G 3 :=
    mul_mem_AugPow_all G hpowerDelta hxj
  have hpow : delta G (C.x i) ^ C.d i ∈ AugPow G (C.d i) := by
    simpa using pow_mem_AugPow G (delta_mem_AugPow_one G (C.x i)) (C.d i)
  have hpow2 : delta G (C.x i) ^ C.d i ∈ AugPow G 2 :=
    AugPow_antitone_of_pos G (by decide) hdi hpow
  have hsecond : delta G (C.x i) ^ C.d i * delta G (C.x j) ∈ AugPow G 3 :=
    mul_mem_AugPow_all G hpow2 hxj
  have hhigher : higherBinomial (delta G (C.x i)) (C.d i) ∈ AugPow G 2 :=
    higherBinomial_mem_AugPow_two (G := G) (g := C.x i) (C.d i)
  have hthird : higherBinomial (delta G (C.x i)) (C.d i) *
      delta G (C.x j) ∈ AugPow G 3 :=
    mul_mem_AugPow_all G hhigher hxj
  rw [← smul_mul_assoc, hlinear, sub_mul, sub_mul]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hfirst hsecond) hthird

theorem i3GeneratorValue_mem (D : GammaFourCoordinates G)
    (u : I3GeneratorIndex C D) :
    i3GeneratorValue C D u ∈ AugPow G 3 := by
  rcases u with i | k | p | a
  · exact x_full_power_mem_AugPow_three C i.1 i.2
  · exact y_full_power_mem_AugPow_three C k
  · exact scaled_quadratic_mem_AugPow_three C p.1.1 p.1.2
  · exact basicProduct_mem_AugPow_three_of_weight C D a.1 a.2

/-- The proposed family, now typed in the actual submodule `I³`. -/
noncomputable def i3Generator (D : GammaFourCoordinates G)
    (u : I3GeneratorIndex C D) : AugPow G 3 :=
  ⟨i3GeneratorValue C D u, i3GeneratorValue_mem C D u⟩

@[simp]
theorem coe_i3Generator (D : GammaFourCoordinates G)
    (u : I3GeneratorIndex C D) :
    (i3Generator C D u : ZG G) = i3GeneratorValue C D u :=
  rfl

theorem i3Generator_linearIndependent
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥) :
    LinearIndependent ℤ (i3Generator C D) := by
  apply LinearIndependent.of_comp (AugPow G 3).subtype
  simpa [Function.comp_def] using
    i3GeneratorValue_linearIndependent C D hclass

/-! ## E3--E7: spanning -/

noncomputable def i3GeneratorSpan (D : GammaFourCoordinates G) :
    Submodule ℤ (ZG G) :=
  Submodule.span ℤ (Set.range (i3GeneratorValue C D))

theorem i3GeneratorValue_mem_span (D : GammaFourCoordinates G)
    (u : I3GeneratorIndex C D) :
    i3GeneratorValue C D u ∈ i3GeneratorSpan C D :=
  Submodule.subset_span (Set.mem_range_self u)

/-- A bounded ordered word of weight at least three is exactly one of the
high basic-product generators. -/
theorem evalWord_mem_i3GeneratorSpan_of_bounded
    (D : GammaFourCoordinates G)
    {word : List (CollectionLetter C D)} (hordered : OrderedWord word)
    (hbounded : BoundedWord C D word)
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D) word) :
    Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) word ∈
      i3GeneratorSpan C D := by
  let a := basicExponentOfBoundedWord C D word hbounded
  have haweight : 3 ≤ basicWeight C D a := by
    simpa only [a, basicWeight_basicExponentOfBoundedWord C D hordered hbounded]
      using hweight
  rw [evalWord_eq_basicProduct_of_bounded C D hordered hbounded]
  have hmem := i3GeneratorValue_mem_span C D
    (Sum.inr (Sum.inr (Sum.inr ⟨a, haweight⟩)))
  simpa [i3GeneratorValue] using hmem

theorem evalWord_x_full_mem_i3GeneratorSpan (D : GammaFourCoordinates G)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l))
        (List.replicate (C.d i) (.x i)) ∈ i3GeneratorSpan C D := by
  have hmem := i3GeneratorValue_mem_span C D (Sum.inl ⟨i, hi⟩)
  simpa [i3GeneratorValue, Certificate.evalWord, collectionLetterValue] using hmem

theorem evalWord_y_full_mem_i3GeneratorSpan (D : GammaFourCoordinates G)
    (k : Fin C.t) :
    Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l))
        (List.replicate (C.e k) (.y k)) ∈ i3GeneratorSpan C D := by
  have hmem := i3GeneratorValue_mem_span C D
    (Sum.inr (Sum.inl k))
  simpa [i3GeneratorValue, Certificate.evalWord, collectionLetterValue] using hmem

theorem scaled_ordered_x_pair_mem_i3GeneratorSpan
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hij : i ≤ j) :
    (C.d i : ℤ) • Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) [.x i, .x j] ∈
      i3GeneratorSpan C D := by
  let p : OrderedXPair C := ⟨(i, j), hij⟩
  have hmem := i3GeneratorValue_mem_span C D
    (Sum.inr (Sum.inr (Sum.inl p)))
  simpa [p, i3GeneratorValue, scaledQuadraticValue, Certificate.evalWord,
    collectionLetterValue] using hmem

/-- E3: if the selected X-letter is the later member of an ordered pair,
its cyclic modulus is still an integral multiple of the retained scaled
quadratic generator. -/
theorem later_modulus_scaled_x_pair_mem_i3GeneratorSpan
    (D : GammaFourCoordinates G) (i j : Fin C.s) (hij : i ≤ j) :
    (C.d j : ℤ) • Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) [.x i, .x j] ∈
      i3GeneratorSpan C D := by
  obtain ⟨q, hq⟩ := C.d_dvd_of_le hij
  have hbase := scaled_ordered_x_pair_mem_i3GeneratorSpan C D i j hij
  have hscaled := (i3GeneratorSpan C D).smul_mem (q : ℤ) hbase
  simpa [hq, Nat.cast_mul, smul_smul, mul_comm, mul_assoc] using hscaled

theorem certificateEval_mem_i3GeneratorSpan (D : GammaFourCoordinates G)
    {cert : Certificate.Cert (CollectionLetter C D)}
    (hwords : Certificate.AllWords (fun word =>
      Certificate.evalWord
          (fun l => delta G (collectionLetterValue C D l)) word ∈
        i3GeneratorSpan C D) cert) :
    Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) cert ∈
      i3GeneratorSpan C D := by
  induction cert with
  | nil => simp [Certificate.eval]
  | cons term tail ih =>
      rw [Certificate.eval_cons]
      apply Submodule.add_mem
      · exact (i3GeneratorSpan C D).smul_mem term.1
          (hwords term (by simp))
      · apply ih
        intro source hsource
        exact hwords source (by simp [hsource])

theorem weight_eq_zero_iff_nil (D : GammaFourCoordinates G)
    (word : List (CollectionLetter C D)) :
    Certificate.weight (collectionLetterWeight C D) word = 0 ↔ word = [] := by
  constructor
  · intro h
    cases word with
    | nil => rfl
    | cons head tail =>
        simp only [Certificate.weight, List.map_cons, List.sum_cons] at h
        have hp := collectionLetterWeight_pos C D head
        omega
  · rintro rfl
    rfl

theorem weight_eq_one_iff_singleton_x (D : GammaFourCoordinates G)
    (word : List (CollectionLetter C D)) :
    Certificate.weight (collectionLetterWeight C D) word = 1 ↔
      ∃ i : Fin C.s, word = [.x i] := by
  constructor
  · intro h
    cases word with
    | nil => simp [Certificate.weight] at h
    | cons head tail =>
        have htail : Certificate.weight (collectionLetterWeight C D) tail = 0 := by
          simp only [Certificate.weight, List.map_cons, List.sum_cons] at h ⊢
          have hp := collectionLetterWeight_pos C D head
          omega
        have htailNil := (weight_eq_zero_iff_nil C D tail).mp htail
        subst tail
        have hhead : collectionLetterWeight C D head = 1 := by
          simpa [Certificate.weight] using h
        cases head with
        | x i => exact ⟨i, rfl⟩
        | y k => simp [collectionLetterWeight] at hhead
        | z l => simp [collectionLetterWeight] at hhead
        | central m => simp [collectionLetterWeight] at hhead
  · rintro ⟨i, rfl⟩
    simp [Certificate.weight, collectionLetterWeight]

/-- E3 in contextual form: when the outside context has total weight one,
the linear term is an integral multiple of the retained scaled quadratic. -/
theorem modulus_smul_linear_context_mem_i3GeneratorSpan
    (D : GammaFourCoordinates G)
    (selected : CollectionLetter C D)
    (before suffix : List (CollectionLetter C D))
    (hbefore : EarlierThan C D selected before)
    (hsuffix : AtLeast selected suffix)
    (hselected : collectionLetterWeight C D selected = 1)
    (houtside : Certificate.weight (collectionLetterWeight C D) before +
        Certificate.weight (collectionLetterWeight C D) suffix = 1) :
    (collectionLetterModulus C D selected : ℤ) •
        Certificate.evalWord
          (fun l => delta G (collectionLetterValue C D l))
          (before ++ [selected] ++ suffix) ∈ i3GeneratorSpan C D := by
  have hcases :
      (Certificate.weight (collectionLetterWeight C D) before = 0 ∧
        Certificate.weight (collectionLetterWeight C D) suffix = 1) ∨
      (Certificate.weight (collectionLetterWeight C D) before = 1 ∧
        Certificate.weight (collectionLetterWeight C D) suffix = 0) := by
    omega
  cases selected with
  | x i =>
      rcases hcases with hright | hleft
      · have hbeforeNil := (weight_eq_zero_iff_nil C D before).mp hright.1
        obtain ⟨j, hsuffixEq⟩ :=
          (weight_eq_one_iff_singleton_x C D suffix).mp hright.2
        subst before
        subst suffix
        have hijLetter : (BasicLetter.x i : CollectionLetter C D) ≤ .x j :=
          hsuffix (.x j) (by simp)
        have hij : i ≤ j := by
          change i.val ≤ j.val
          exact hijLetter
        simpa [collectionLetterModulus, Certificate.evalWord,
          collectionLetterValue] using
          (scaled_ordered_x_pair_mem_i3GeneratorSpan C D i j hij)
      · obtain ⟨j, hbeforeEq⟩ :=
          (weight_eq_one_iff_singleton_x C D before).mp hleft.1
        have hsuffixNil := (weight_eq_zero_iff_nil C D suffix).mp hleft.2
        subst before
        subst suffix
        have hjiLetter : (BasicLetter.x j : CollectionLetter C D) < .x i :=
          hbefore (.x j) (by simp)
        have hji : j ≤ i := by
          change j.val ≤ i.val
          exact hjiLetter.le
        simpa [collectionLetterModulus, Certificate.evalWord,
          collectionLetterValue] using
          (later_modulus_scaled_x_pair_mem_i3GeneratorSpan C D j i hji)
  | y k => simp [collectionLetterWeight] at hselected
  | z l => simp [collectionLetterWeight] at hselected
  | central m => simp [collectionLetterWeight] at hselected

/-- E4--E7: every ordered alphabet word of assigned weight at least three
belongs to the span of Tahara's four proposed generator families. -/
theorem orderedEvalWord_mem_i3GeneratorSpan
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥) :
    ∀ word : List (CollectionLetter C D), OrderedWord word →
      3 ≤ Certificate.weight (collectionLetterWeight C D) word →
      Certificate.evalWord
          (fun l => delta G (collectionLetterValue C D l)) word ∈
        i3GeneratorSpan C D := by
  let P : (CollectionLetter C D → ℕ) → Prop := fun exponent =>
    ∀ word : List (CollectionLetter C D), OrderedWord word →
      wordExponent C D word = exponent →
      3 ≤ Certificate.weight (collectionLetterWeight C D) word →
      Certificate.evalWord
          (fun l => delta G (collectionLetterValue C D l)) word ∈
        i3GeneratorSpan C D
  have hall : ∀ exponent, P exponent := by
    intro exponent
    apply (collectionExponentLT_wellFounded C D).induction exponent
    intro exponent ih word hordered hexponent hweight
    by_cases hbounded : BoundedWord C D word
    · exact evalWord_mem_i3GeneratorSpan_of_bounded C D hordered hbounded hweight
    · rw [BoundedWord] at hbounded
      push_neg at hbounded
      obtain ⟨selected, hoverfull⟩ := hbounded
      have hoverfull' : collectionLetterModulus C D selected ≤
          word.count selected := hoverfull
      obtain ⟨before, after, hdecomp, hbeforeOrdered, hbefore, hafter⟩ :=
        orderedWord_decompose C D selected word hordered
      let m := collectionLetterModulus C D selected
      let n := word.count selected
      let suffix := List.replicate (n - m) selected ++ after
      have hsuffix : AtLeast selected suffix := by
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · have : l = selected := List.eq_of_mem_replicate hl
          subst l
          exact le_rfl
        · exact (hafter l hl).le
      have hnm : m + (n - m) = n := Nat.add_sub_of_le hoverfull'
      have hword : word =
          before ++ List.replicate m selected ++ suffix := by
        rw [hdecomp]
        change before ++ List.replicate n selected ++ after = _
        rw [← hnm, List.replicate_add]
        simp only [suffix, List.append_assoc]
      let outsideWeight :=
        Certificate.weight (collectionLetterWeight C D) before +
          Certificate.weight (collectionLetterWeight C D) suffix
      let selectedWeight := collectionLetterWeight C D selected
      by_cases hhigh : 3 ≤ outsideWeight + selectedWeight
      · obtain ⟨cert, heval, hcertOrdered, hcertWeight, hcertSmaller⟩ :=
          exists_contextualPowerReduction C D hclass selected before suffix
            hbeforeOrdered hbefore hsuffix
        have hcertWords : Certificate.AllWords (fun output =>
            Certificate.evalWord
                (fun l => delta G (collectionLetterValue C D l)) output ∈
              i3GeneratorSpan C D) cert := by
          intro term hterm
          have hlt : CollectionExponentLT C D (wordExponent C D term.2) exponent := by
            rw [← hexponent, hword]
            exact hcertSmaller term hterm
          apply ih (wordExponent C D term.2) hlt term.2
          · exact hcertOrdered term hterm
          · rfl
          · have hw := hcertWeight term hterm
            dsimp only [outsideWeight, selectedWeight] at hhigh
            omega
        have hcertMem := certificateEval_mem_i3GeneratorSpan C D hcertWords
        rw [hword]
        rw [← heval]
        exact hcertMem
      · have hlow : outsideWeight + selectedWeight ≤ 2 := by omega
        have hselectedPos := collectionLetterWeight_pos C D selected
        cases selected with
        | x i =>
            have hselectedWeight : selectedWeight = 1 := rfl
            have houtside : outsideWeight ≤ 1 := by omega
            by_cases houtZero : outsideWeight = 0
            · have hbeforeZero :
                  Certificate.weight (collectionLetterWeight C D) before = 0 := by
                dsimp only [outsideWeight] at houtZero
                omega
              have hsuffixZero :
                  Certificate.weight (collectionLetterWeight C D) suffix = 0 := by
                dsimp only [outsideWeight] at houtZero
                omega
              have hbeforeNil := (weight_eq_zero_iff_nil C D before).mp hbeforeZero
              have hsuffixNil := (weight_eq_zero_iff_nil C D suffix).mp hsuffixZero
              have hi : 3 ≤ C.d i := by
                rw [hword] at hweight
                simp [hbeforeNil, hsuffixNil, m, Certificate.weight,
                  collectionLetterWeight, collectionLetterModulus] at hweight
                exact hweight
              rw [hword]
              simpa [hbeforeNil, hsuffixNil, m, collectionLetterModulus] using
                (evalWord_x_full_mem_i3GeneratorSpan C D i hi)
            · have houtOne : outsideWeight = 1 := by omega
              obtain ⟨cert, heval, hcertOrdered, hcertWeight, hcertSmaller⟩ :=
                exists_contextualNonlinearPowerReduction C D hclass (.x i)
                  before suffix hbeforeOrdered hbefore hsuffix
              have hcertWords : Certificate.AllWords (fun output =>
                  Certificate.evalWord
                      (fun l => delta G (collectionLetterValue C D l)) output ∈
                    i3GeneratorSpan C D) cert := by
                intro term hterm
                have hlt : CollectionExponentLT C D
                    (wordExponent C D term.2) exponent := by
                  rw [← hexponent, hword]
                  exact hcertSmaller term hterm
                apply ih (wordExponent C D term.2) hlt term.2
                · exact hcertOrdered term hterm
                · rfl
                · have hw := hcertWeight term hterm
                  dsimp only [outsideWeight] at houtOne
                  simp only [collectionLetterWeight] at hw
                  omega
              have hcertMem := certificateEval_mem_i3GeneratorSpan C D hcertWords
              have hlinearMem :=
                modulus_smul_linear_context_mem_i3GeneratorSpan C D (.x i)
                  before suffix hbefore hsuffix rfl (by
                    dsimp only [outsideWeight] at houtOne
                    exact houtOne)
              have heval' : Certificate.eval
                    (fun l => delta G (collectionLetterValue C D l)) cert =
                  Certificate.evalWord
                      (fun l => delta G (collectionLetterValue C D l)) word +
                    (C.d i : ℤ) • Certificate.evalWord
                      (fun l => delta G (collectionLetterValue C D l))
                      (before ++ [.x i] ++ suffix) := by
                simpa only [m, collectionLetterModulus, hword] using heval
              have hsub := (i3GeneratorSpan C D).sub_mem hcertMem hlinearMem
              rw [heval'] at hsub
              simpa [collectionLetterModulus] using hsub
        | y k =>
            have houtZero : outsideWeight = 0 := by
              change outsideWeight + 2 ≤ 2 at hlow
              omega
            have hbeforeZero :
                Certificate.weight (collectionLetterWeight C D) before = 0 := by
              dsimp only [outsideWeight] at houtZero
              omega
            have hsuffixZero :
                Certificate.weight (collectionLetterWeight C D) suffix = 0 := by
              dsimp only [outsideWeight] at houtZero
              omega
            have hbeforeNil := (weight_eq_zero_iff_nil C D before).mp hbeforeZero
            have hsuffixNil := (weight_eq_zero_iff_nil C D suffix).mp hsuffixZero
            rw [hword]
            simpa [hbeforeNil, hsuffixNil, m, collectionLetterModulus] using
              (evalWord_y_full_mem_i3GeneratorSpan C D k)
        | z l =>
            simp [selectedWeight, collectionLetterWeight] at hlow
        | central q =>
            simp [selectedWeight, collectionLetterWeight] at hlow
  intro word hordered hweight
  exact hall (wordExponent C D word) word hordered rfl hweight

/-- E7: the proposed integral span is exactly the third augmentation power. -/
theorem i3GeneratorSpan_eq_AugPow_three
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥) :
    i3GeneratorSpan C D = AugPow G 3 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    rcases hx with ⟨u, rfl⟩
    exact i3GeneratorValue_mem C D u
  · rw [← orderedWeightedSpan_eq_AugPow C D hclass (by omega : 1 ≤ 3)]
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with ⟨word, hordered, hweight, rfl⟩
    exact orderedEvalWord_mem_i3GeneratorSpan C D hclass word hordered hweight

/-- E1--E15 assembled into the actual integral basis of `I³`. -/
noncomputable def i3Basis (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥) :
    Module.Basis (I3GeneratorIndex C D) ℤ (AugPow G 3) :=
  (Module.Basis.span (i3GeneratorValue_linearIndependent C D hclass)).map
    (LinearEquiv.ofEq (i3GeneratorSpan C D) (AugPow G 3)
      (i3GeneratorSpan_eq_AugPow_three C D hclass))

@[simp]
theorem coe_i3Basis (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥) (u : I3GeneratorIndex C D) :
    ((i3Basis C D hclass u : AugPow G 3) : ZG G) =
      i3GeneratorValue C D u := by
  change ((i3Basis C D hclass u : AugPow G 3) : ZG G) = _
  change (((Module.Basis.span
      (i3GeneratorValue_linearIndependent C D hclass)) u :
        i3GeneratorSpan C D) : ZG G) = i3GeneratorValue C D u
  exact Module.Basis.span_apply
    (i3GeneratorValue_linearIndependent C D hclass) u

/-! ## E16--E18: the third dimension subgroup -/

theorem d_dvd_i3Generator_xLinearCoordinate
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (u : I3GeneratorIndex C D) :
    (C.d i : ℤ) ∣
      (basicProductBasis C D).repr (i3GeneratorValue C D u)
        (xLinearBasicExponent C D i) := by
  rcases u with j | k | p | a
  · by_cases hji : j.1 = i
    · subst i
      rw [i3GeneratorValue,
        basicProductBasis_repr_x_full_at_xLinear C D hclass]
      exact dvd_neg.mpr (dvd_refl _)
    · rw [i3GeneratorValue,
        basicProductBasis_repr_x_full_at_other_xLinear C D hclass]
      · exact dvd_zero _
      · exact Ne.symm hji
  · rw [i3GeneratorValue,
      basicProductBasis_repr_y_full_at_xLinear C D hclass]
    exact dvd_zero _
  · by_cases hdi : C.d i = 2
    · by_cases hp : p = diagonalOrderedXPair C i
      · subst p
        rw [i3GeneratorValue]
        have hcoord :
            (basicProductBasis C D).repr
                (scaledQuadraticValue C (diagonalOrderedXPair C i))
                (xLinearBasicExponent C D i) = -4 := by
          simpa [scaledQuadraticValue, diagonalOrderedXPair, pow_two] using
            (basicProductBasis_repr_scaled_square_two_at_xLinear
              C D hclass i hdi)
        rw [hcoord, hdi]
        norm_num
      · rw [i3GeneratorValue,
          basicProductBasis_repr_scaledQuadratic_at_xLinear_eq_zero_of_ne_diag
            C D hclass i hdi p hp]
        exact dvd_zero _
    · have hdi3 : 3 ≤ C.d i := by
        have := C.d_ge_two i
        omega
      rw [i3GeneratorValue,
        basicProductBasis_repr_scaledQuadratic_at_xLinear_of_target_three
          C D hclass p i hdi3]
      exact dvd_zero _
  · rw [i3GeneratorValue,
      basicProductBasis_repr_high_at_low C D a.1
        (xLinearBasicExponent C D i) a.2 (by
          rw [basicWeight_xLinearBasicExponent]
          omega)]
    exact dvd_zero _

theorem d_dvd_AugPow_three_xLinearCoordinate
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (v : AugPow G 3) :
    (C.d i : ℤ) ∣
      (basicProductBasis C D).repr (v : ZG G)
        (xLinearBasicExponent C D i) := by
  let b := i3Basis C D hclass
  let coord := basicProductCoordinate C D (xLinearBasicExponent C D i)
  have hsum := b.sum_repr v
  have hsumZG := congrArg (AugPow G 3).subtype hsum
  have hcoord := congrArg coord hsumZG
  simp only [map_sum, map_zsmul, smul_eq_mul] at hcoord
  have hb : ∀ u, coord ((AugPow G 3).subtype (b u)) =
      coord (i3GeneratorValue C D u) := by
    intro u
    exact congrArg coord (coe_i3Basis C D hclass u)
  simp_rw [hb] at hcoord
  have hcoord' :
      (∑ u, b.repr v u * coord (i3GeneratorValue C D u)) = coord (v : ZG G) := by
    exact hcoord
  rw [← basicProductCoordinate_apply, ← hcoord']
  apply Finset.dvd_sum
  intro u _hu
  rcases d_dvd_i3Generator_xLinearCoordinate C D hclass i u with ⟨q, hq⟩
  refine ⟨b.repr v u * q, ?_⟩
  simp only [coord, basicProductCoordinate_apply] at hq ⊢
  rw [hq]
  ring

/-- The pure linear `X_i` coefficient in the Pascal expansion of a bounded
normal word is its normal `X_i` exponent. -/
theorem basicPascalCoeff_xLinear (D : GammaFourCoordinates G)
    (a : BasicExponent C D) (i : Fin C.s) :
    basicPascalCoeff C D a (xLinearBasicExponent C D i) =
      (a.xExp i).val := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, xLinearBasicExponent,
    xOnlyBasicExponent, zeroBasicExponent_yExp,
    zeroBasicExponent_zExp, zeroBasicExponent_centralExp,
    Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The pure linear `Y_k` coefficient in the Pascal expansion of a bounded
normal word is its normal `Y_k` exponent. -/
theorem basicPascalCoeff_yLinear (D : GammaFourCoordinates G)
    (a : BasicExponent C D) (k : Fin C.t) :
    basicPascalCoeff C D a (yLinearBasicExponent C D k) =
      (a.yExp k).val := by
  classical
  simp only [basicPascalCoeff, pascalCoeff, yLinearBasicExponent,
    yOnlyBasicExponent, zeroBasicExponent_xExp,
    zeroBasicExponent_zExp, zeroBasicExponent_centralExp,
    Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one, one_mul,
    mul_one]
  rw [Finset.prod_eq_single k]
  · simp
  · intro l _ hlk
    simp [hlk]
  · simp

theorem delta_eq_groupBasisElement_collectionExponent_sub_one
    (D : GammaFourCoordinates G) (g : G) :
    delta G g =
      groupBasisElement C D (collectionExponent C D g) - 1 := by
  rw [delta, groupBasisElement, basicGroupWord_collectionExponent]

/-- The `X_i` basic-product coordinate of `g - 1` reads the corresponding
normal exponent of `g`. -/
theorem basicProductBasis_repr_delta_at_xLinear
    (D : GammaFourCoordinates G) (g : G) (i : Fin C.s) :
    (basicProductBasis C D).repr (delta G g)
        (xLinearBasicExponent C D i) =
      ((collectionExponent C D g).xExp i).val := by
  rw [delta_eq_groupBasisElement_collectionExponent_sub_one C D, map_sub]
  change
    (basicProductBasis C D).repr
        (groupBasisElement C D (collectionExponent C D g))
        (xLinearBasicExponent C D i) -
      (basicProductBasis C D).repr 1 (xLinearBasicExponent C D i) = _
  rw [basicProductBasis_repr_groupBasisElement,
    basicProductBasis_repr_one, basicPascalCoeff_xLinear]
  simp [xLinearBasicExponent_ne_zero C D i]

/-- The analogous coordinate identity in weight two. -/
theorem basicProductBasis_repr_delta_at_yLinear
    (D : GammaFourCoordinates G) (g : G) (k : Fin C.t) :
    (basicProductBasis C D).repr (delta G g)
        (yLinearBasicExponent C D k) =
      ((collectionExponent C D g).yExp k).val := by
  rw [delta_eq_groupBasisElement_collectionExponent_sub_one C D, map_sub]
  change
    (basicProductBasis C D).repr
        (groupBasisElement C D (collectionExponent C D g))
        (yLinearBasicExponent C D k) -
      (basicProductBasis C D).repr 1 (yLinearBasicExponent C D k) = _
  rw [basicProductBasis_repr_groupBasisElement,
    basicProductBasis_repr_one, basicPascalCoeff_yLinear]
  simp [yLinearBasicExponent_ne_zero C D k]

/-- E16: membership of `g - 1` in `I^3` forces all bounded weight-one
coordinates of `g` to vanish. -/
theorem collectionExponent_x_eq_zero_of_delta_mem_AugPow_three
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    {g : G} (hg : delta G g ∈ AugPow G 3) :
    (collectionExponent C D g).xExp = xZero C := by
  let v : AugPow G 3 := ⟨delta G g, hg⟩
  funext i
  apply Fin.ext
  have hdvdZ := d_dvd_AugPow_three_xLinearCoordinate C D hclass i v
  rw [basicProductBasis_repr_delta_at_xLinear C D] at hdvdZ
  have hdvdN : C.d i ∣ ((collectionExponent C D g).xExp i).val := by
    exact_mod_cast hdvdZ
  have hlt := ((collectionExponent C D g).xExp i).isLt
  have hzero : ((collectionExponent C D g).xExp i).val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvdN hlt
  simpa [xZero] using hzero

/-- The first half of E16, expressed intrinsically in the group. -/
theorem mem_gamma_two_of_delta_mem_AugPow_three
    (C : CyclicCoordinates G) (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥)
    {g : G} (hg : delta G g ∈ AugPow G 3) :
    g ∈ gamma G 2 := by
  have hxCollection :=
    collectionExponent_x_eq_zero_of_delta_mem_AugPow_three C D hclass hg
  have hx := xExponent_basicGroupWord C D (collectionExponent C D g)
  rw [basicGroupWord_collectionExponent, hxCollection] at hx
  have hspec := xExponent_spec C g
  rw [hx, xWord_zero] at hspec
  simpa only [EqMod, inv_one, mul_one] using hspec

/-! The following four coefficient functions expose the coordinates of an
element of `I³` in the explicit basis above. -/

noncomputable def i3XCoefficient (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥) (v : AugPow G 3)
    (i : {i : Fin C.s // 3 ≤ C.d i}) : ℤ :=
  (i3Basis C D hclass).repr v (Sum.inl i)

noncomputable def i3YCoefficient (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥) (v : AugPow G 3) (k : Fin C.t) : ℤ :=
  (i3Basis C D hclass).repr v (Sum.inr (Sum.inl k))

noncomputable def i3QuadraticCoefficient (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥) (v : AugPow G 3)
    (p : OrderedXPair C) : ℤ :=
  (i3Basis C D hclass).repr v (Sum.inr (Sum.inr (Sum.inl p)))

noncomputable def i3HighCoefficient (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥) (v : AugPow G 3)
    (a : {a : BasicExponent C D // 3 ≤ basicWeight C D a}) : ℤ :=
  (i3Basis C D hclass).repr v (Sum.inr (Sum.inr (Sum.inr a)))

/-- Expansion of an element of `I³` in the four concrete generator
families, now as an equality in the ambient group ring. -/
theorem proposedI3Combination_i3Coefficients
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (v : AugPow G 3) :
    proposedI3Combination C D
        (i3XCoefficient C D hclass v)
        (i3YCoefficient C D hclass v)
        (i3QuadraticCoefficient C D hclass v)
        (i3HighCoefficient C D hclass v) = (v : ZG G) := by
  let b := i3Basis C D hclass
  calc
    proposedI3Combination C D
        (i3XCoefficient C D hclass v)
        (i3YCoefficient C D hclass v)
        (i3QuadraticCoefficient C D hclass v)
        (i3HighCoefficient C D hclass v) =
        ∑ u, b.repr v u • i3GeneratorValue C D u := by
          simp [proposedI3Combination, i3GeneratorValue,
            i3XCoefficient, i3YCoefficient, i3QuadraticCoefficient,
            i3HighCoefficient, Fintype.sum_sum_type, add_assoc, b]
    _ = ∑ u, b.repr v u • ((b u : AugPow G 3) : ZG G) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [coe_i3Basis C D hclass]
    _ = (((∑ u, b.repr v u • b u) : AugPow G 3) : ZG G) := by
          change (∑ u, b.repr v u • (AugPow G 3).subtype (b u)) =
            (AugPow G 3).subtype (∑ u, b.repr v u • b u)
          rw [map_sum]
          simp only [map_zsmul]
    _ = (v : ZG G) := by rw [b.sum_repr]

theorem basicPascalCoeff_xSquare_eq_zero_of_xExp_eq_zero
    (D : GammaFourCoordinates G) (a : BasicExponent C D)
    (ha : a.xExp = xZero C) (i : Fin C.s) (hi : 3 ≤ C.d i) :
    basicPascalCoeff C D a (xSquareBasicExponent C D i hi) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff]
  have hx :
      (∏ j, ((a.xExp j).val.choose
        ((xSquareBasicExponent C D i hi).xExp j).val : ℤ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ha]
    simp [xZero, xSquareBasicExponent, xOnlyBasicExponent]
  rw [hx]
  simp

theorem basicPascalCoeff_xPair_eq_zero_of_xExp_eq_zero
    (D : GammaFourCoordinates G) (a : BasicExponent C D)
    (ha : a.xExp = xZero C) (i j : Fin C.s) (hij : i < j) :
    basicPascalCoeff C D a (xPairBasicExponent C D i j hij) = 0 := by
  classical
  simp only [basicPascalCoeff, pascalCoeff]
  have hx :
      (∏ l, ((a.xExp l).val.choose
        ((xPairBasicExponent C D i j hij).xExp l).val : ℤ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ha, xPairBasicExponent_xExp_left]
    simp [xZero]
  rw [hx]
  simp

theorem basicProductBasis_repr_delta_at_xSquare_eq_zero
    (D : GammaFourCoordinates G) (g : G)
    (hx : (collectionExponent C D g).xExp = xZero C)
    (i : Fin C.s) (hi : 3 ≤ C.d i) :
    (basicProductBasis C D).repr (delta G g)
        (xSquareBasicExponent C D i hi) = 0 := by
  rw [delta_eq_groupBasisElement_collectionExponent_sub_one C D, map_sub]
  change
    (basicProductBasis C D).repr
        (groupBasisElement C D (collectionExponent C D g))
        (xSquareBasicExponent C D i hi) -
      (basicProductBasis C D).repr 1
        (xSquareBasicExponent C D i hi) = 0
  rw [basicProductBasis_repr_groupBasisElement,
    basicProductBasis_repr_one,
    basicPascalCoeff_xSquare_eq_zero_of_xExp_eq_zero C D _ hx]
  simp [xSquareBasicExponent_ne_zero C D i hi]

theorem basicProductBasis_repr_delta_at_xPair_eq_zero
    (D : GammaFourCoordinates G) (g : G)
    (hx : (collectionExponent C D g).xExp = xZero C)
    (i j : Fin C.s) (hij : i < j) :
    (basicProductBasis C D).repr (delta G g)
        (xPairBasicExponent C D i j hij) = 0 := by
  rw [delta_eq_groupBasisElement_collectionExponent_sub_one C D, map_sub]
  change
    (basicProductBasis C D).repr
        (groupBasisElement C D (collectionExponent C D g))
        (xPairBasicExponent C D i j hij) -
      (basicProductBasis C D).repr 1
        (xPairBasicExponent C D i j hij) = 0
  rw [basicProductBasis_repr_groupBasisElement,
    basicProductBasis_repr_one,
    basicPascalCoeff_xPair_eq_zero_of_xExp_eq_zero C D _ hx]
  have hne : xPairBasicExponent C D i j hij ≠ zeroBasicExponent C D := by
    intro heq
    have h := congrArg
      (fun a : BasicExponent C D => (a.xExp i).val) heq
    simp at h
  simp [hne]

/-- E17: in the `I³`-basis expansion of `g - 1`, vanishing normal
weight-one coordinates kills both the retained X-power family and the
scaled-quadratic family. -/
theorem i3_x_and_quadratic_coefficients_eq_zero_of_delta
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    {g : G} (hg : delta G g ∈ AugPow G 3)
    (hx : (collectionExponent C D g).xExp = xZero C) :
    (let v : AugPow G 3 := ⟨delta G g, hg⟩
     (∀ i, i3XCoefficient C D hclass v i = 0) ∧
       ∀ p, i3QuadraticCoefficient C D hclass v p = 0) := by
  let v : AugPow G 3 := ⟨delta G g, hg⟩
  let rX := i3XCoefficient C D hclass v
  let rY := i3YCoefficient C D hclass v
  let rQ := i3QuadraticCoefficient C D hclass v
  let rH := i3HighCoefficient C D hclass v
  have hsum : proposedI3Combination C D rX rY rQ rH = delta G g := by
    simpa [v, rX, rY, rQ, rH] using
      proposedI3Combination_i3Coefficients C D hclass v
  have hrX : ∀ i, rX i = 0 := by
    intro i
    apply retainedX_coefficient_eq_zero_of_xLinearCoordinate
      C D hclass rX rY rQ rH i
    rw [hsum, basicProductBasis_repr_delta_at_xLinear C D, hx]
    simp [xZero]
  have hQtwo : ∀ i, C.d i = 2 →
      rQ (diagonalOrderedXPair C i) = 0 := by
    intro i hdi
    apply diagonalTwo_coefficient_eq_zero_of_xLinearCoordinate
      C D hclass rX rY rQ rH i hdi
    rw [hsum, basicProductBasis_repr_delta_at_xLinear C D, hx]
    simp [xZero]
  have hQdiag : ∀ i, rQ (diagonalOrderedXPair C i) = 0 := by
    intro i
    by_cases hdi : C.d i = 2
    · exact hQtwo i hdi
    · have hi : 3 ≤ C.d i := by
        have := C.d_ge_two i
        omega
      apply diagonalThree_coefficient_eq_zero_of_xSquareCoordinate
        C D hclass rX rY rQ rH hrX hQtwo i hi
      rw [hsum]
      exact basicProductBasis_repr_delta_at_xSquare_eq_zero C D g hx i hi
  have hrQ : ∀ p, rQ p = 0 := by
    intro p
    rcases lt_or_eq_of_le p.2 with hp | hp
    · apply offDiagonal_coefficient_eq_zero_of_xPairCoordinate
        C D hclass rX rY rQ rH hrX hQdiag p.1.1 p.1.2 hp
      rw [hsum]
      exact basicProductBasis_repr_delta_at_xPair_eq_zero
        C D g hx p.1.1 p.1.2 hp
    · have peq : p = diagonalOrderedXPair C p.1.1 := by
        apply Subtype.ext
        exact Prod.ext rfl hp.symm
      rw [peq]
      exact hQdiag p.1.1
  exact ⟨hrX, hrQ⟩

/-- Once the X-related coefficients vanish, the `Y_k` coordinate of an
arbitrary proposed `I³` combination is a multiple of `e_k`. -/
theorem e_dvd_proposedI3Combination_yLinearCoordinate
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    (rX : {i : Fin C.s // 3 ≤ C.d i} → ℤ)
    (rY : Fin C.t → ℤ)
    (rQ : OrderedXPair C → ℤ)
    (rH : {a : BasicExponent C D // 3 ≤ basicWeight C D a} → ℤ)
    (hrX : ∀ i, rX i = 0) (hrQ : ∀ p, rQ p = 0)
    (k : Fin C.t) :
    (C.e k : ℤ) ∣
      (basicProductBasis C D).repr
        (proposedI3Combination C D rX rY rQ rH)
        (yLinearBasicExponent C D k) := by
  let coord := basicProductCoordinate C D (yLinearBasicExponent C D k)
  have hx :
      (∑ i, rX i * coord (delta G (C.x i.1) ^ C.d i.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hrX i]
    simp
  have hy :
      (∑ l, rY l * coord (delta G (C.y l) ^ C.e l)) =
        rY k * (-(C.e k : ℤ)) := by
    rw [Finset.sum_eq_single k]
    · simp only [coord, basicProductCoordinate_apply]
      rw [basicProductBasis_repr_y_full_at_yLinear C D hclass]
    · intro l _ hlk
      simp only [coord, basicProductCoordinate_apply]
      rw [basicProductBasis_repr_y_full_at_other_yLinear
        C D hclass l k (fun h => hlk h.symm)]
      simp
    · simp
  have hq :
      (∑ p, rQ p * coord (scaledQuadraticValue C p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [hrQ p]
    simp
  have hh :
      (∑ a, rH a * coord (basicProduct C D a.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp only [coord, basicProductCoordinate_apply]
    rw [basicProductBasis_repr_high_at_low C D a.1
      (yLinearBasicExponent C D k) a.2 (by simp)]
    simp
  have hcoord :
      coord (proposedI3Combination C D rX rY rQ rH) =
        rY k * (-(C.e k : ℤ)) := by
    simp only [proposedI3Combination, map_add, map_sum, map_zsmul,
      smul_eq_mul]
    rw [hx, hy, hq, hh]
    simp
  change (C.e k : ℤ) ∣
    coord (proposedI3Combination C D rX rY rQ rH)
  rw [hcoord]
  refine ⟨-rY k, ?_⟩
  ring

/-- E18: the remaining `Y_k` pivots force all bounded weight-two normal
coordinates of `g` to vanish. -/
theorem collectionExponent_y_eq_zero_of_delta_mem_AugPow_three
    (D : GammaFourCoordinates G) (hclass : gamma G 5 = ⊥)
    {g : G} (hg : delta G g ∈ AugPow G 3) :
    (collectionExponent C D g).yExp = yZero C := by
  let v : AugPow G 3 := ⟨delta G g, hg⟩
  let rX := i3XCoefficient C D hclass v
  let rY := i3YCoefficient C D hclass v
  let rQ := i3QuadraticCoefficient C D hclass v
  let rH := i3HighCoefficient C D hclass v
  have hx :=
    collectionExponent_x_eq_zero_of_delta_mem_AugPow_three C D hclass hg
  have hzero :=
    i3_x_and_quadratic_coefficients_eq_zero_of_delta C D hclass hg hx
  have hrX : ∀ i, rX i = 0 := by
    simpa [v, rX] using hzero.1
  have hrQ : ∀ p, rQ p = 0 := by
    simpa [v, rQ] using hzero.2
  have hsum : proposedI3Combination C D rX rY rQ rH = delta G g := by
    simpa [v, rX, rY, rQ, rH] using
      proposedI3Combination_i3Coefficients C D hclass v
  funext k
  apply Fin.ext
  have hdvdZ := e_dvd_proposedI3Combination_yLinearCoordinate
    C D hclass rX rY rQ rH hrX hrQ k
  rw [hsum, basicProductBasis_repr_delta_at_yLinear C D] at hdvdZ
  have hdvdN : C.e k ∣ ((collectionExponent C D g).yExp k).val := by
    exact_mod_cast hdvdZ
  have hlt := ((collectionExponent C D g).yExp k).isLt
  have hzeroK : ((collectionExponent C D g).yExp k).val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvdN hlt
  simpa [yZero] using hzeroK

/-- The third dimension-subgroup equality proved from the explicit
integral basis of `I³`. -/
theorem delta_mem_AugPow_three_iff_mem_gamma_three
    (C : CyclicCoordinates G) (D : GammaFourCoordinates G)
    (hclass : gamma G 5 = ⊥) (g : G) :
    delta G g ∈ AugPow G 3 ↔ g ∈ gamma G 3 := by
  constructor
  · intro hg
    have hg2 := mem_gamma_two_of_delta_mem_AugPow_three C D hclass hg
    have hxCollection :=
      collectionExponent_x_eq_zero_of_delta_mem_AugPow_three C D hclass hg
    have hyCollection :=
      collectionExponent_y_eq_zero_of_delta_mem_AugPow_three C D hclass hg
    have hx := xExponent_basicGroupWord C D (collectionExponent C D g)
    rw [basicGroupWord_collectionExponent, hxCollection] at hx
    have hy := yExponent_basicGroupWord C D (collectionExponent C D g)
    rw [basicGroupWord_collectionExponent,
      xForwardRemainder_eq_of_mem_gamma2 C hg2 hx,
      hyCollection] at hy
    have hspec := yExponent_spec C (⟨g, hg2⟩ : gamma G 2)
    rw [hy, yWord_zero] at hspec
    simpa only [EqMod, inv_one, mul_one] using hspec
  · intro hg
    exact delta_gamma_mem 3 hg

end CyclicCoordinates

end Tahara
