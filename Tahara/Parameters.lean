import Tahara.Specification

/-! Additive closure facts for the explicit parameter conditions. -/

namespace Tahara

variable {G : Type*} [Group G]

@[simp]
theorem sum_ite_neg {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : (i : ι) → p i → ℤ) :
    (∑ i, if h : p i then -f i h else 0) =
      -(∑ i, if h : p i then f i h else 0) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]

@[simp]
theorem sum_ite_ite_neg {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p]
    (q : (i : ι) → p i → Prop) [∀ i h, Decidable (q i h)]
    (f : (i : ι) → (hp : p i) → q i hp → ℤ) :
    (∑ i, if hp : p i then if hq : q i hp then -f i hp hq else 0 else 0) =
      -(∑ i, if hp : p i then if hq : q i hp then f i hp hq else 0 else 0) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : p i
  · by_cases hq : q i hp <;> simp [hp, hq]
  · simp [hp]

@[simp]
theorem sum_ite_add {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f g : (i : ι) → p i → ℤ) :
    (∑ i, if h : p i then f i h + g i h else 0) =
      (∑ i, if h : p i then f i h else 0) +
      (∑ i, if h : p i then g i h else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]

@[simp]
theorem sum_ite_ite_add {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p]
    (q : (i : ι) → p i → Prop) [∀ i h, Decidable (q i h)]
    (f g : (i : ι) → (hp : p i) → q i hp → ℤ) :
    (∑ i, if hp : p i then if hq : q i hp then f i hp hq + g i hp hq else 0 else 0) =
      (∑ i, if hp : p i then if hq : q i hp then f i hp hq else 0 else 0) +
      (∑ i, if hp : p i then if hq : q i hp then g i hp hq else 0 else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : p i
  · by_cases hq : q i hp <;> simp [hp, hq]
  · simp [hp]

@[simp] theorem Parameters.zero_u {s t : ℕ} (p : StrictPair s) :
    (0 : Parameters s t).u p = 0 := rfl
@[simp] theorem Parameters.zero_v {s t : ℕ} (i : Fin s) (k : Fin t) :
    (0 : Parameters s t).v i k = 0 := rfl
@[simp] theorem Parameters.zero_v' {s t : ℕ} (i : Fin s) (k : Fin t) :
    (0 : Parameters s t).v' i k = 0 := rfl
@[simp] theorem Parameters.zero_w {s t : ℕ} (p : WeakTriple s) :
    (0 : Parameters s t).w p = 0 := rfl
@[simp] theorem Parameters.zero_w' {s t : ℕ} (p : PrimeTriple s) :
    (0 : Parameters s t).w' p = 0 := rfl
@[simp] theorem Parameters.zero_w'' {s t : ℕ} (p : DoublePrimeTriple s) :
    (0 : Parameters s t).w'' p = 0 := rfl

@[simp] theorem Parameters.add_u {s t : ℕ} (P Q : Parameters s t) (p : StrictPair s) :
    (P + Q).u p = P.u p + Q.u p := rfl
@[simp] theorem Parameters.add_v {s t : ℕ} (P Q : Parameters s t) (i : Fin s) (k : Fin t) :
    (P + Q).v i k = P.v i k + Q.v i k := rfl
@[simp] theorem Parameters.add_v' {s t : ℕ} (P Q : Parameters s t) (i : Fin s) (k : Fin t) :
    (P + Q).v' i k = P.v' i k + Q.v' i k := rfl
@[simp] theorem Parameters.add_w {s t : ℕ} (P Q : Parameters s t) (p : WeakTriple s) :
    (P + Q).w p = P.w p + Q.w p := rfl
@[simp] theorem Parameters.add_w' {s t : ℕ} (P Q : Parameters s t) (p : PrimeTriple s) :
    (P + Q).w' p = P.w' p + Q.w' p := rfl
@[simp] theorem Parameters.add_w'' {s t : ℕ} (P Q : Parameters s t)
    (p : DoublePrimeTriple s) : (P + Q).w'' p = P.w'' p + Q.w'' p := rfl

@[simp] theorem Parameters.neg_u {s t : ℕ} (P : Parameters s t) (p : StrictPair s) :
    (-P).u p = -P.u p := rfl
@[simp] theorem Parameters.neg_v {s t : ℕ} (P : Parameters s t) (i : Fin s) (k : Fin t) :
    (-P).v i k = -P.v i k := rfl
@[simp] theorem Parameters.neg_v' {s t : ℕ} (P : Parameters s t) (i : Fin s) (k : Fin t) :
    (-P).v' i k = -P.v' i k := rfl
@[simp] theorem Parameters.neg_w {s t : ℕ} (P : Parameters s t) (p : WeakTriple s) :
    (-P).w p = -P.w p := rfl
@[simp] theorem Parameters.neg_w' {s t : ℕ} (P : Parameters s t) (p : PrimeTriple s) :
    (-P).w' p = -P.w' p := rfl
@[simp] theorem Parameters.neg_w'' {s t : ℕ} (P : Parameters s t)
    (p : DoublePrimeTriple s) : (-P).w'' p = -P.w'' p := rfl

theorem admissible_zero (C : CyclicCoordinates G) :
    AdmissibleExplicit C (0 : Parameters C.s C.t) := by
  constructor <;> intros <;> simp

theorem AdmissibleExplicit.neg {C : CyclicCoordinates G} {P : Parameters C.s C.t}
    (hP : AdmissibleExplicit C P) : AdmissibleExplicit C (-P) := by
  constructor
  · intro i
    simp [hP.t2 i]
  · intro i j hij
    have h := congrArg Neg.neg (hP.t3 i j hij)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij
    have h := congrArg Neg.neg (hP.t4 i j hij)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro q
    have h := congrArg Neg.neg (hP.t5 q)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i k
    have h := congrArg Neg.neg (hP.t6 i k)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij
    have h := dvd_neg.mpr (hP.t7 i j hij)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij
    have h := dvd_neg.mpr (hP.t8 i j hij)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij
    have h := dvd_neg.mpr (hP.t9 i j hij)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro q
    rcases hP.t10 q with ⟨h₁, h₂, h₃⟩
    constructor
    · have h := dvd_neg.mpr h₁
      simp at h ⊢
      exact h
    constructor
    · have h := dvd_neg.mpr h₂
      simp at h ⊢
      exact h
    · have h := dvd_neg.mpr h₃
      simp at h ⊢
      exact h
  · intro i k
    have h := dvd_neg.mpr (hP.t11 i k)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij k
    have h := dvd_neg.mpr (hP.t12 i j hij k)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i l
    have h := dvd_neg.mpr (hP.t13 i l)
    simp at h ⊢
    abel_nf at h ⊢
    exact h
  · intro k
    simpa using (dvd_neg.mpr (hP.t14 k))
  · intro k l hkl
    have h := dvd_neg.mpr (hP.t15 k l hkl)
    simp at h ⊢
    abel_nf at h ⊢
    exact h

theorem AdmissibleExplicit.add {C : CyclicCoordinates G} {P Q : Parameters C.s C.t}
    (hP : AdmissibleExplicit C P) (hQ : AdmissibleExplicit C Q) :
    AdmissibleExplicit C (P + Q) := by
  constructor
  · intro i
    simp [hP.t2 i, hQ.t2 i]
  · intro i j hij
    have h := congrArg₂ (· + ·) (hP.t3 i j hij) (hQ.t3 i j hij)
    simp [add_mul, mul_add] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij
    have h := congrArg₂ (· + ·) (hP.t4 i j hij) (hQ.t4 i j hij)
    simp [add_mul, mul_add] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro q
    have h := congrArg₂ (· + ·) (hP.t5 q) (hQ.t5 q)
    simp [mul_add] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i k
    have h := congrArg₂ (· + ·) (hP.t6 i k) (hQ.t6 i k)
    simp [add_mul, mul_add] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij
    have h := dvd_add (hP.t7 i j hij) (hQ.t7 i j hij)
    simp [add_mul] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij
    have h := dvd_add (hP.t8 i j hij) (hQ.t8 i j hij)
    simp [add_mul] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij
    have h := dvd_add (hP.t9 i j hij) (hQ.t9 i j hij)
    simp [add_mul] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro q
    rcases hP.t10 q with ⟨hp₁, hp₂, hp₃⟩
    rcases hQ.t10 q with ⟨hq₁, hq₂, hq₃⟩
    constructor
    · have h := dvd_add hp₁ hq₁
      simpa [add_mul, mul_add] using h
    constructor
    · have h := dvd_add hp₂ hq₂
      simpa [add_mul, mul_add] using h
    · have h := dvd_add hp₃ hq₃
      simpa [add_mul, mul_add] using h
  · intro i k
    have h := dvd_add (hP.t11 i k) (hQ.t11 i k)
    simp [add_mul] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i j hij k
    have h := dvd_add (hP.t12 i j hij k) (hQ.t12 i j hij k)
    simp [add_mul] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro i l
    have h := dvd_add (hP.t13 i l) (hQ.t13 i l)
    simp [add_mul, Finset.sum_add_distrib] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro k
    have h := dvd_add (hP.t14 k) (hQ.t14 k)
    simp [add_mul, Finset.sum_add_distrib] at h ⊢
    abel_nf at h ⊢
    exact h
  · intro k l hkl
    have h := dvd_add (hP.t15 k l hkl) (hQ.t15 k l hkl)
    simp [add_mul, Finset.sum_add_distrib] at h ⊢
    abel_nf at h ⊢
    exact h

end Tahara
