import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Integral Pascal inversion

This is the one-coordinate arithmetic core of D4--D5.  The theorem is
stated on the shifted interval `h = p + k`, so every subtraction is guarded
by the explicit hypothesis `p ≤ q`.  All coefficients live in `ℤ`; no field
or division is introduced.
-/

namespace Tahara

open scoped BigOperators

/-- D4: one entry of the product of the Pascal matrix with its signed
inverse. -/
theorem pascal_one_coordinate_inverse {p q : ℕ} (hpq : p ≤ q) :
    (∑ k ∈ Finset.range (q - p + 1),
        (-1 : ℤ) ^ k * (q.choose (p + k) : ℤ) * ((p + k).choose p : ℤ)) =
      if p = q then 1 else 0 := by
  calc
    (∑ k ∈ Finset.range (q - p + 1),
        (-1 : ℤ) ^ k * (q.choose (p + k) : ℤ) * ((p + k).choose p : ℤ)) =
        (q.choose p : ℤ) *
          ∑ k ∈ Finset.range (q - p + 1),
            (-1 : ℤ) ^ k * ((q - p).choose k : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkq : p + k ≤ q := by
        have := Finset.mem_range.mp hk
        omega
      have hcNat := Nat.choose_mul hkq (Nat.le_add_right p k)
      have hc :
          (q.choose (p + k) : ℤ) * ((p + k).choose p : ℤ) =
            (q.choose p : ℤ) * ((q - p).choose k : ℤ) := by
        exact_mod_cast (by simpa using hcNat)
      calc
        (-1 : ℤ) ^ k * (q.choose (p + k) : ℤ) * ((p + k).choose p : ℤ) =
            (-1 : ℤ) ^ k *
              ((q.choose (p + k) : ℤ) * ((p + k).choose p : ℤ)) := by ring
        _ = (-1 : ℤ) ^ k *
              ((q.choose p : ℤ) * ((q - p).choose k : ℤ)) := by rw [hc]
        _ = (q.choose p : ℤ) *
              ((-1 : ℤ) ^ k * ((q - p).choose k : ℤ)) := by ring
    _ = if p = q then 1 else 0 := by
      rw [Int.alternating_sum_range_choose]
      by_cases h : p = q
      · subst q
        simp
      · have hpq' : p < q := lt_of_le_of_ne hpq h
        have hsub : q - p ≠ 0 := ne_of_gt (Nat.sub_pos_of_lt hpq')
        simp [h, hsub]

/-- The same finite Pascal convolution in the reverse matrix order. -/
theorem pascal_one_coordinate_inverse_reverse {p q : ℕ} (hpq : p ≤ q) :
    (∑ k ∈ Finset.range (q - p + 1),
        (-1 : ℤ) ^ (q - p - k) * (q.choose (p + k) : ℤ) *
          ((p + k).choose p : ℤ)) = if p = q then 1 else 0 := by
  calc
    (∑ k ∈ Finset.range (q - p + 1),
        (-1 : ℤ) ^ (q - p - k) * (q.choose (p + k) : ℤ) *
          ((p + k).choose p : ℤ)) =
        (q.choose p : ℤ) *
          ∑ k ∈ Finset.range (q - p + 1),
            (-1 : ℤ) ^ (q - p - k) * ((q - p).choose k : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkq : p + k ≤ q := by
        have := Finset.mem_range.mp hk
        omega
      have hcNat := Nat.choose_mul hkq (Nat.le_add_right p k)
      have hc :
          (q.choose (p + k) : ℤ) * ((p + k).choose p : ℤ) =
            (q.choose p : ℤ) * ((q - p).choose k : ℤ) := by
        exact_mod_cast (by simpa using hcNat)
      calc
        (-1 : ℤ) ^ (q - p - k) * (q.choose (p + k) : ℤ) *
            ((p + k).choose p : ℤ) =
            (-1 : ℤ) ^ (q - p - k) *
              ((q.choose (p + k) : ℤ) * ((p + k).choose p : ℤ)) := by ring
        _ = (-1 : ℤ) ^ (q - p - k) *
              ((q.choose p : ℤ) * ((q - p).choose k : ℤ)) := by rw [hc]
        _ = (q.choose p : ℤ) *
              ((-1 : ℤ) ^ (q - p - k) * ((q - p).choose k : ℤ)) := by ring
    _ = (q.choose p : ℤ) *
          ∑ k ∈ Finset.range (q - p + 1),
            (-1 : ℤ) ^ k * ((q - p).choose k : ℤ) := by
      congr 1
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hkle : k ≤ q - p := by omega
      have hidx : q - p + 1 - 1 - k = q - p - k := by omega
      rw [hidx, Nat.choose_symm hkle]
      rw [Nat.sub_sub_self hkle]
    _ = if p = q then 1 else 0 := by
      rw [Int.alternating_sum_range_choose]
      by_cases h : p = q
      · subst q
        simp
      · have hpq' : p < q := lt_of_le_of_ne hpq h
        have hsub : q - p ≠ 0 := ne_of_gt (Nat.sub_pos_of_lt hpq')
        simp [h, hsub]

/-- The finite one-coordinate Pascal matrix and its signed inverse multiply
to the identity.  Summing over all bounded exponents is convenient later;
the binomial coefficients make every term outside `p ≤ a ≤ q` vanish. -/
theorem pascal_fin_inverse {m : ℕ} (p q : Fin m) :
    (∑ a : Fin m,
        (q.val.choose a.val : ℤ) *
          ((-1 : ℤ) ^ (a.val - p.val) * (a.val.choose p.val : ℤ))) =
      if p = q then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range fun a : ℕ =>
    (q.val.choose a : ℤ) *
      ((-1 : ℤ) ^ (a - p.val) * (a.choose p.val : ℤ))]
  by_cases hpq : p.val ≤ q.val
  · have hqm : q.val < m := q.isLt
    have hsub : Finset.Icc p.val q.val ⊆ Finset.range m := by
      intro a ha
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 hqm)
    have hzero : ∀ a ∈ Finset.range m, a ∉ Finset.Icc p.val q.val →
        (q.val.choose a : ℤ) *
          ((-1 : ℤ) ^ (a - p.val) * (a.choose p.val : ℤ)) = 0 := by
      intro a _ ha
      simp only [Finset.mem_Icc, not_and_or, not_le] at ha
      rcases ha with hap | hqa
      · rw [Nat.choose_eq_zero_of_lt hap]
        simp
      · rw [Nat.choose_eq_zero_of_lt hqa]
        simp
    rw [← Finset.sum_subset hsub hzero]
    calc
      (∑ a ∈ Finset.Icc p.val q.val,
          (q.val.choose a : ℤ) *
            ((-1 : ℤ) ^ (a - p.val) * (a.choose p.val : ℤ))) =
          ∑ k ∈ Finset.range (q.val - p.val + 1),
            (-1 : ℤ) ^ k * (q.val.choose (p.val + k) : ℤ) *
              ((p.val + k).choose p.val : ℤ) := by
        apply Finset.sum_bij (fun a _ => a - p.val)
        · intro a ha
          rw [Finset.mem_range]
          have ha' := Finset.mem_Icc.mp ha
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          have h₁ := (Finset.mem_Icc.mp ha₁).1
          have h₂ := (Finset.mem_Icc.mp ha₂).1
          omega
        · intro k hk
          refine ⟨p.val + k, ?_, ?_⟩
          · rw [Finset.mem_Icc]
            have hk' := Finset.mem_range.mp hk
            omega
          · omega
        · intro a ha
          have ha' := Finset.mem_Icc.mp ha
          have hapa : p.val + (a - p.val) = a := Nat.add_sub_of_le ha'.1
          rw [hapa]
          ring
      _ = if p.val = q.val then 1 else 0 := pascal_one_coordinate_inverse hpq
      _ = if p = q then 1 else 0 := by
        by_cases h : p = q
        · subst q
          simp
        · have hv : p.val ≠ q.val := fun hv => h (Fin.ext hv)
          simp [h, hv]
  · have hqp : q.val < p.val := Nat.lt_of_not_ge hpq
    have hzero : ∀ a ∈ Finset.range m,
        (q.val.choose a : ℤ) *
          ((-1 : ℤ) ^ (a - p.val) * (a.choose p.val : ℤ)) = 0 := by
      intro a _
      by_cases ha : a ≤ q.val
      · have hap : a < p.val := lt_of_le_of_lt ha hqp
        rw [Nat.choose_eq_zero_of_lt hap]
        simp
      · have hqa : q.val < a := Nat.lt_of_not_ge ha
        rw [Nat.choose_eq_zero_of_lt hqa]
        simp
    rw [Finset.sum_eq_zero hzero]
    have hpne : p ≠ q := by
      intro h
      subst q
      exact (Nat.lt_irrefl _ hqp)
    simp [hpne]

/-- The bounded one-coordinate convolution in the reverse order. -/
theorem pascal_fin_inverse_reverse {m : ℕ} (p q : Fin m) :
    (∑ a : Fin m,
        ((-1 : ℤ) ^ (q.val - a.val) * (q.val.choose a.val : ℤ)) *
          (a.val.choose p.val : ℤ)) =
      if p = q then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range fun a : ℕ =>
    ((-1 : ℤ) ^ (q.val - a) * (q.val.choose a : ℤ)) *
      (a.choose p.val : ℤ)]
  by_cases hpq : p.val ≤ q.val
  · have hqm : q.val < m := q.isLt
    have hsub : Finset.Icc p.val q.val ⊆ Finset.range m := by
      intro a ha
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 hqm)
    have hzero : ∀ a ∈ Finset.range m, a ∉ Finset.Icc p.val q.val →
        ((-1 : ℤ) ^ (q.val - a) * (q.val.choose a : ℤ)) *
          (a.choose p.val : ℤ) = 0 := by
      intro a _ ha
      simp only [Finset.mem_Icc, not_and_or, not_le] at ha
      rcases ha with hap | hqa
      · rw [Nat.choose_eq_zero_of_lt hap]
        simp
      · rw [Nat.choose_eq_zero_of_lt hqa]
        simp
    rw [← Finset.sum_subset hsub hzero]
    calc
      (∑ a ∈ Finset.Icc p.val q.val,
          ((-1 : ℤ) ^ (q.val - a) * (q.val.choose a : ℤ)) *
            (a.choose p.val : ℤ)) =
          ∑ k ∈ Finset.range (q.val - p.val + 1),
            (-1 : ℤ) ^ (q.val - p.val - k) *
              (q.val.choose (p.val + k) : ℤ) *
                ((p.val + k).choose p.val : ℤ) := by
        apply Finset.sum_bij (fun a _ => a - p.val)
        · intro a ha
          rw [Finset.mem_range]
          have ha' := Finset.mem_Icc.mp ha
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          have h₁ := (Finset.mem_Icc.mp ha₁).1
          have h₂ := (Finset.mem_Icc.mp ha₂).1
          omega
        · intro k hk
          refine ⟨p.val + k, ?_, ?_⟩
          · rw [Finset.mem_Icc]
            have hk' := Finset.mem_range.mp hk
            omega
          · omega
        · intro a ha
          have ha' := Finset.mem_Icc.mp ha
          have hapa : p.val + (a - p.val) = a := Nat.add_sub_of_le ha'.1
          have hexp : q.val - a = q.val - p.val - (a - p.val) := by omega
          rw [hapa]
          rw [hexp]
      _ = if p.val = q.val then 1 else 0 :=
        pascal_one_coordinate_inverse_reverse hpq
      _ = if p = q then 1 else 0 := by
        by_cases h : p = q
        · subst q
          simp
        · have hv : p.val ≠ q.val := fun hv => h (Fin.ext hv)
          simp [h, hv]
  · have hqp : q.val < p.val := Nat.lt_of_not_ge hpq
    have hzero : ∀ a ∈ Finset.range m,
        ((-1 : ℤ) ^ (q.val - a) * (q.val.choose a : ℤ)) *
          (a.choose p.val : ℤ) = 0 := by
      intro a _
      by_cases ha : a ≤ q.val
      · have hap : a < p.val := lt_of_le_of_lt ha hqp
        rw [Nat.choose_eq_zero_of_lt hap]
        simp
      · have hqa : q.val < a := Nat.lt_of_not_ge ha
        rw [Nat.choose_eq_zero_of_lt hqa]
        simp
    rw [Finset.sum_eq_zero hzero]
    have hpne : p ≠ q := by
      intro h
      subst q
      exact (Nat.lt_irrefl _ hqp)
    simp [hpne]

/-- A dependent finite box of bounded exponents. -/
abbrev BoundedExponent {ι : Type*} (m : ι → ℕ) :=
  (i : ι) → Fin (m i)

/-- The entry of the multivariable Pascal matrix. -/
def pascalCoeff {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (upper lower : BoundedExponent m) : ℤ :=
  ∏ i, ((upper i).val.choose (lower i).val : ℤ)

/-- The entry of the signed inverse Pascal matrix. -/
def pascalInverseCoeff {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (upper lower : BoundedExponent m) : ℤ :=
  ∏ i, (-1 : ℤ) ^ ((upper i).val - (lower i).val) *
    ((upper i).val.choose (lower i).val : ℤ)

/-- D5 for an arbitrary dependent finite exponent box: the tensor product
of the one-coordinate Pascal matrices has the tensor product of the signed
inverses as its inverse, over `ℤ`. -/
theorem pascal_box_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (p q : BoundedExponent m) :
    (∑ a : BoundedExponent m,
        pascalCoeff m q a * pascalInverseCoeff m a p) =
      if p = q then 1 else 0 := by
  classical
  calc
    (∑ a : BoundedExponent m,
        pascalCoeff m q a * pascalInverseCoeff m a p) =
        ∑ a : BoundedExponent m,
          ∏ i, ((q i).val.choose (a i).val : ℤ) *
            ((-1 : ℤ) ^ ((a i).val - (p i).val) *
              ((a i).val.choose (p i).val : ℤ)) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [pascalCoeff, pascalInverseCoeff, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a : Fin (m i),
          ((q i).val.choose a.val : ℤ) *
            ((-1 : ℤ) ^ (a.val - (p i).val) *
              (a.val.choose (p i).val : ℤ)) := by
      rw [Fintype.prod_sum]
    _ = ∏ i, if p i = q i then 1 else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      exact pascal_fin_inverse (p i) (q i)
    _ = if p = q then 1 else 0 := by
      by_cases hpq : p = q
      · subst q
        simp
      · have hpoint : ∃ i, p i ≠ q i := by
          simpa only [Function.ne_iff] using hpq
        obtain ⟨i, hi⟩ := hpoint
        rw [if_neg hpq]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi]

/-- D5 in the reverse matrix order.  Both identities are retained
explicitly, avoiding any appeal to finite-dimensional linear algebra over a
field. -/
theorem pascal_box_inverse_reverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (p q : BoundedExponent m) :
    (∑ a : BoundedExponent m,
        pascalInverseCoeff m q a * pascalCoeff m a p) =
      if p = q then 1 else 0 := by
  classical
  calc
    (∑ a : BoundedExponent m,
        pascalInverseCoeff m q a * pascalCoeff m a p) =
        ∑ a : BoundedExponent m,
          ∏ i,
            ((-1 : ℤ) ^ ((q i).val - (a i).val) *
              ((q i).val.choose (a i).val : ℤ)) *
                ((a i).val.choose (p i).val : ℤ) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [pascalCoeff, pascalInverseCoeff, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a : Fin (m i),
          ((-1 : ℤ) ^ ((q i).val - a.val) *
            ((q i).val.choose a.val : ℤ)) *
              (a.val.choose (p i).val : ℤ) := by
      rw [Fintype.prod_sum]
    _ = ∏ i, if p i = q i then 1 else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      exact pascal_fin_inverse_reverse (p i) (q i)
    _ = if p = q then 1 else 0 := by
      by_cases hpq : p = q
      · subst q
        simp
      · have hpoint : ∃ i, p i ≠ q i := by
          simpa only [Function.ne_iff] using hpq
        obtain ⟨i, hi⟩ := hpoint
        rw [if_neg hpq]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi]

end Tahara
