import Tahara.BasicProducts
import Tahara.PascalTransform
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered noncommutative binomial expansions

This file proves the exact multivariable expansions needed in D2--D3.  The
ambient ring may be noncommutative: factors remain in increasing `Fin`
order, while only the integral scalar coefficients are commuted.
-/

namespace Tahara

open scoped BigOperators

/-- Left-to-right product over `Fin n`, exposed recursively. -/
def finOrderedProduct {R : Type*} [Monoid R] : {n : ℕ} → (Fin n → R) → R
  | 0, _ => 1
  | _ + 1, f => f 0 * finOrderedProduct (fun i => f i.succ)

theorem finOrderedProduct_eq_orderedProduct {R : Type*} [Monoid R]
    {n : ℕ} (f : Fin n → R) :
    finOrderedProduct f = orderedProduct f := by
  unfold orderedProduct
  rw [Fin.sort_univ]
  induction n with
  | zero => simp [finOrderedProduct]
  | succ n ih =>
      rw [List.finRange_succ_eq_map]
      simp only [List.map_cons, List.prod_cons, List.map_map]
      rw [finOrderedProduct]
      congr 1
      exact ih (fun i => f i.succ)

theorem finOrderedProduct_eq_one {R : Type*} [Monoid R] :
    ∀ {n : ℕ} (f : Fin n → R), (∀ i, f i = 1) → finOrderedProduct f = 1 := by
  intro n
  induction n with
  | zero => intro f hf; rfl
  | succ n ih =>
      intro f hf
      rw [finOrderedProduct, hf 0, one_mul]
      exact ih (fun i => f i.succ) (fun i => hf i.succ)

/-- An ordered product with only one possibly nonidentity factor evaluates
to that factor. -/
theorem finOrderedProduct_eq_single {R : Type*} [Monoid R] :
    ∀ {n : ℕ} (f : Fin n → R) (i : Fin n),
      (∀ j, j ≠ i → f j = 1) → finOrderedProduct f = f i := by
  intro n
  induction n with
  | zero =>
      intro f i
      exact Fin.elim0 i
  | succ n ih =>
      intro f i hf
      rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i, hi⟩
      · subst i
        rw [finOrderedProduct]
        rw [finOrderedProduct_eq_one (fun j => f j.succ)
          (fun j => hf j.succ (Fin.succ_ne_zero j))]
        simp
      · rw [hi] at hf ⊢
        rw [finOrderedProduct]
        rw [hf 0 (Fin.succ_ne_zero i).symm, one_mul]
        apply ih
        intro j hj
        apply hf
        exact fun h => hj (Fin.succ_injective n h)

/-- An ordered product with precisely two possibly nonidentity factors, in
their increasing index order. -/
theorem finOrderedProduct_eq_pair {R : Type*} [Monoid R] :
    ∀ {n : ℕ} (f : Fin n → R) (i j : Fin n), i < j →
      (∀ k, k ≠ i → k ≠ j → f k = 1) →
        finOrderedProduct f = f i * f j := by
  intro n
  induction n with
  | zero =>
      intro f i
      exact Fin.elim0 i
  | succ n ih =>
      intro f i j hij hf
      rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i, hi⟩
      · subst i
        rcases Fin.eq_zero_or_eq_succ j with hj | ⟨j, hj⟩
        · subst j
          simp at hij
        · rw [hj] at hij hf ⊢
          rw [finOrderedProduct]
          congr 1
          apply finOrderedProduct_eq_single
          intro k hkj
          apply hf k.succ
          · exact Fin.succ_ne_zero k
          · exact fun h => hkj (Fin.succ_injective n h)
      · rw [hi] at hij hf ⊢
        rcases Fin.eq_zero_or_eq_succ j with hj | ⟨j, hj⟩
        · subst j
          simp at hij
        · rw [hj] at hij hf ⊢
          rw [finOrderedProduct]
          rw [hf 0 (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm,
            one_mul]
          apply ih (fun k => f k.succ) i j
          · exact Fin.succ_lt_succ_iff.mp hij
          · intro k hki hkj
            apply hf k.succ
            · exact fun h => hki (Fin.succ_injective n h)
            · exact fun h => hkj (Fin.succ_injective n h)

/-- Distribute a left-to-right product over coordinatewise finite sums.
No commutativity of the ambient multiplication is used. -/
theorem finOrderedProduct_sum {R : Type*} [Semiring R] :
    ∀ {n : ℕ} (κ : Fin n → Type*) [∀ i, Fintype (κ i)]
      (f : ∀ i, κ i → R),
      finOrderedProduct (fun i => ∑ a : κ i, f i a) =
        ∑ a : ∀ i, κ i, finOrderedProduct (fun i => f i (a i)) := by
  intro n
  induction n with
  | zero =>
      intro κ _ f
      simp [finOrderedProduct]
  | succ n ih =>
      intro κ _ f
      rw [finOrderedProduct]
      simp only [finOrderedProduct]
      rw [ih (fun i => κ i.succ) (fun i a => f i.succ a)]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (Fin.insertNthEquiv κ 0)
      intro a
      simp

/-- A binomial expansion padded with zero coefficients to the whole bounded
coordinate range. -/
theorem one_add_pow_fin {R : Type*} [Ring R] (B : R)
    {m : ℕ} (n : Fin m) :
    (1 + B) ^ n.val =
      ∑ k : Fin m, (n.val.choose k.val : ℤ) • B ^ k.val := by
  rw [Fin.sum_univ_eq_sum_range fun k : ℕ =>
    (n.val.choose k : ℤ) • B ^ k]
  have hbinomial := (Commute.one_right B).add_pow n.val
  rw [add_comm] at hbinomial
  have hsmall : Finset.range (n.val + 1) ⊆ Finset.range m :=
    Finset.range_mono (Nat.succ_le_iff.mpr n.isLt)
  have hzero : ∀ k ∈ Finset.range m, k ∉ Finset.range (n.val + 1) →
      (n.val.choose k : ℤ) • B ^ k = 0 := by
    intro k _ hk
    have hnk : n.val < k := by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk
    rw [Nat.choose_eq_zero_of_lt hnk]
    simp
  rw [← Finset.sum_subset hsmall hzero]
  simpa only [one_pow, mul_one, Nat.cast_ofNat, Int.ofNat_eq_coe,
    Int.cast_natCast, natCast_zsmul, nsmul_eq_mul, Nat.cast_comm] using hbinomial

/-- The inverse binomial expansion, again padded to the whole bounded
coordinate range. -/
theorem pow_one_add_fin {R : Type*} [Ring R] (B : R)
    {m : ℕ} (n : Fin m) :
    B ^ n.val =
      ∑ k : Fin m,
        ((-1 : ℤ) ^ (n.val - k.val) * (n.val.choose k.val : ℤ)) •
          (1 + B) ^ k.val := by
  rw [Fin.sum_univ_eq_sum_range fun k : ℕ =>
    ((-1 : ℤ) ^ (n.val - k) * (n.val.choose k : ℤ)) •
      (1 + B) ^ k]
  have hbinomial := ((Commute.one_right (1 + B)).neg_right).add_pow n.val
  have hsmall : Finset.range (n.val + 1) ⊆ Finset.range m :=
    Finset.range_mono (Nat.succ_le_iff.mpr n.isLt)
  have hzero : ∀ k ∈ Finset.range m, k ∉ Finset.range (n.val + 1) →
      ((-1 : ℤ) ^ (n.val - k) * (n.val.choose k : ℤ)) •
        (1 + B) ^ k = 0 := by
    intro k _ hk
    have hnk : n.val < k := by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk
    rw [Nat.choose_eq_zero_of_lt hnk]
    simp
  rw [← Finset.sum_subset hsmall hzero]
  have hleft : (1 + B) + -1 = B := by abel
  rw [hleft] at hbinomial
  rw [hbinomial]
  apply Finset.sum_congr rfl
  intro k _
  rw [zsmul_eq_mul]
  calc
    (1 + B) ^ k * (-1) ^ (n.val - k) * (n.val.choose k : R) =
        (1 + B) ^ k *
          ((((-1 : ℤ) ^ (n.val - k) * (n.val.choose k : ℤ)) : ℤ) : R) := by
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, mul_assoc]
    _ = ((((-1 : ℤ) ^ (n.val - k) * (n.val.choose k : ℤ)) : ℤ) : R) *
          (1 + B) ^ k :=
      (Int.cast_commute
        ((-1 : ℤ) ^ (n.val - k) * (n.val.choose k : ℤ))
        ((1 + B) ^ k)).eq.symm

theorem mul_zsmul_mul_zsmul {R : Type*} [Ring R]
    (c d : ℤ) (x y : R) :
    (c • x) * (d • y) = (c * d) • (x * y) := by
  simp only [zsmul_eq_mul, Int.cast_mul]
  calc
    (c : R) * x * ((d : R) * y) =
        (c : R) * (x * (d : R)) * y := by simp [mul_assoc]
    _ = (c : R) * ((d : R) * x) * y := by
      rw [(Int.cast_commute d x).eq]
    _ = ((c : R) * (d : R)) * (x * y) := by simp [mul_assoc]

/-- Integral scalars can be extracted from an ordered product even though
the remaining factors need not commute. -/
theorem finOrderedProduct_zsmul {R : Type*} [Ring R] :
    ∀ {n : ℕ} (c : Fin n → ℤ) (f : Fin n → R),
      finOrderedProduct (fun i => c i • f i) =
        finOrderedProduct c • finOrderedProduct f := by
  intro n
  induction n with
  | zero =>
      intro c f
      simp [finOrderedProduct]
  | succ n ih =>
      intro c f
      rw [finOrderedProduct, finOrderedProduct, finOrderedProduct]
      rw [ih (fun i => c i.succ) (fun i => f i.succ)]
      exact mul_zsmul_mul_zsmul _ _ _ _

/-- An ordered product whose `i`th factor has augmentation degree `w i`
has the sum of those degrees.  Zero degrees are allowed. -/
theorem finOrderedProduct_mem_AugPow {G : Type*} [Group G] :
    ∀ {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ZG G),
      (∀ i, f i ∈ AugPow G (w i)) →
      finOrderedProduct f ∈ AugPow G (∑ i, w i) := by
  intro n
  induction n with
  | zero =>
      intro w f hf
      simp [finOrderedProduct, AugPow]
  | succ n ih =>
      intro w f hf
      rw [finOrderedProduct]
      have htail := ih (fun i => w i.succ) (fun i => f i.succ)
        (fun i => hf i.succ)
      have hmul := mul_mem_AugPow_all G (hf 0) htail
      simpa only [Fin.sum_univ_succ] using hmul

/-- D2 on one dependent block: ordered powers of `1+B_i` expand in the
ordered monomials in the `B_i`. -/
theorem finOrderedProduct_one_add_pow {R : Type*} [Ring R]
    {n : ℕ} (m : Fin n → ℕ) (B : Fin n → R)
    (a : BoundedExponent m) :
    finOrderedProduct (fun i => (1 + B i) ^ (a i).val) =
      ∑ b : BoundedExponent m,
        pascalCoeff m a b •
          finOrderedProduct (fun i => B i ^ (b i).val) := by
  simp_rw [one_add_pow_fin]
  rw [finOrderedProduct_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [finOrderedProduct_zsmul]
  rw [finOrderedProduct_eq_orderedProduct, orderedProduct_eq_finset_prod]
  rfl

/-- D3 on one dependent block: ordered monomials in `B_i` expand in the
ordered powers of `1+B_i` with signed Pascal coefficients. -/
theorem finOrderedProduct_pow_one_add {R : Type*} [Ring R]
    {n : ℕ} (m : Fin n → ℕ) (B : Fin n → R)
    (a : BoundedExponent m) :
    finOrderedProduct (fun i => B i ^ (a i).val) =
      ∑ b : BoundedExponent m,
        pascalInverseCoeff m a b •
          finOrderedProduct (fun i => (1 + B i) ^ (b i).val) := by
  rw [show (fun i => B i ^ (a i).val) =
      (fun i => ∑ k : Fin (m i),
        ((-1 : ℤ) ^ ((a i).val - k.val) * ((a i).val.choose k.val : ℤ)) •
          (1 + B i) ^ k.val) from
    funext fun i => pow_one_add_fin (B i) (a i)]
  rw [finOrderedProduct_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [finOrderedProduct_zsmul]
  rw [finOrderedProduct_eq_orderedProduct, orderedProduct_eq_finset_prod]
  rfl

end Tahara
