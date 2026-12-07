import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# The integral group ring and augmentation powers

`AugPow n` is the integral span of products of exactly `n` group
differences.  For positive `n` this is the usual `n`-th power of the
augmentation ideal; defining it this way keeps the noncommutative content
explicit.
-/

namespace Tahara

variable (G : Type*) [Group G]

noncomputable section

abbrev ZG := MonoidAlgebra ℤ G

def delta (g : G) : ZG G :=
  MonoidAlgebra.single g 1 - 1

@[simp]
theorem delta_one : delta G 1 = 0 := by
  simp [delta, MonoidAlgebra.one_def]

def deltaWord (word : List G) : ZG G :=
  (word.map (delta G)).prod

@[simp]
theorem deltaWord_nil : deltaWord G [] = 1 := rfl

@[simp]
theorem deltaWord_cons (g : G) (word : List G) :
    deltaWord G (g :: word) = delta G g * deltaWord G word := rfl

@[simp]
theorem deltaWord_append (left right : List G) :
    deltaWord G (left ++ right) = deltaWord G left * deltaWord G right := by
  simp [deltaWord, List.map_append, List.prod_append]

def positiveAugPow (n : ℕ) : Submodule ℤ (ZG G) :=
  Submodule.span ℤ {x | ∃ word : List G, word.length = n ∧ deltaWord G word = x}

def AugPow (n : ℕ) : Submodule ℤ (ZG G) :=
  if n = 0 then ⊤ else positiveAugPow G n

theorem AugPow_eq_positive {n : ℕ} (hn : n ≠ 0) :
    AugPow G n = positiveAugPow G n := by
  simp [AugPow, hn]

theorem deltaWord_mem_positiveAugPow (word : List G) :
    deltaWord G word ∈ positiveAugPow G word.length := by
  apply Submodule.subset_span
  exact ⟨word, rfl, rfl⟩

theorem deltaWord_mem_AugPow (word : List G) (h : word.length ≠ 0) :
    deltaWord G word ∈ AugPow G word.length := by
  rw [AugPow_eq_positive G h]
  exact deltaWord_mem_positiveAugPow G word

theorem delta_mem_AugPow_one (g : G) : delta G g ∈ AugPow G 1 := by
  simpa [deltaWord] using deltaWord_mem_AugPow G [g] (by simp)

def augmentation : ZG G →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun _ : G => LinearMap.id)

omit [Group G] in
@[simp] theorem augmentation_single (g : G) (z : ℤ) :
    augmentation G (MonoidAlgebra.single g z) = z := by
  exact Finsupp.lsum_single ℤ (fun _ : G => LinearMap.id) g z

@[simp]
theorem augmentation_one : augmentation G (1 : ZG G) = 1 := by
  rw [show (1 : ZG G) = MonoidAlgebra.single 1 1 by rfl]
  exact augmentation_single G 1 1

@[simp]
theorem augmentation_delta (g : G) : augmentation G (delta G g) = 0 := by
  simp [delta]

theorem positiveAugPow_one_le_ker :
    positiveAugPow G 1 ≤ LinearMap.ker (augmentation G) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨word, hlen, rfl⟩
      rw [List.length_eq_one_iff] at hlen
      rcases hlen with ⟨g, rfl⟩
      simp [LinearMap.mem_ker, deltaWord]
  | zero => simp
  | add x y _ _ hx hy =>
      simpa [LinearMap.mem_ker] using congrArg₂ (· + ·) hx hy
  | smul z x _ hx =>
      rw [LinearMap.mem_ker] at hx ⊢
      rw [map_smul, hx, smul_zero]

theorem sub_augmentation_smul_one_mem (x : ZG G) :
    x - augmentation G x • (1 : ZG G) ∈ positiveAugPow G 1 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add g z x hg hz ih =>
      let xM : ZG G := x
      change xM - augmentation G xM • (1 : ZG G) ∈ positiveAugPow G 1 at ih
      change (MonoidAlgebra.single g z + xM) -
        augmentation G (MonoidAlgebra.single g z + xM) • (1 : ZG G) ∈
          positiveAugPow G 1
      have hdelta : z • delta G g ∈ positiveAugPow G 1 :=
        Submodule.smul_mem _ z <| by
          apply Submodule.subset_span
          exact ⟨[g], by simp, by simp [deltaWord]⟩
      have hsingle :
          MonoidAlgebra.single g z - z • (1 : ZG G) = z • delta G g := by
        simp [delta, MonoidAlgebra.one_def, smul_sub]
      rw [map_add, augmentation_single, add_smul]
      have hrearrange :
          MonoidAlgebra.single g z + xM -
              (z • (1 : ZG G) + augmentation G xM • (1 : ZG G)) =
            (MonoidAlgebra.single g z - z • (1 : ZG G)) +
              (xM - augmentation G xM • (1 : ZG G)) := by
        abel
      rw [hrearrange, hsingle]
      exact Submodule.add_mem _ hdelta ih

theorem ker_augmentation_le_positiveAugPow_one :
    LinearMap.ker (augmentation G) ≤ positiveAugPow G 1 := by
  intro x hx
  have h := sub_augmentation_smul_one_mem G x
  rw [LinearMap.mem_ker] at hx
  simpa [hx] using h

theorem AugPow_one_eq_ker_augmentation :
    AugPow G 1 = LinearMap.ker (augmentation G) := by
  rw [AugPow_eq_positive G (by decide)]
  exact le_antisymm (positiveAugPow_one_le_ker G)
    (ker_augmentation_le_positiveAugPow_one G)

theorem mul_mem_positiveAugPow {p q : ℕ} {x y : ZG G}
    (hx : x ∈ positiveAugPow G p) (hy : y ∈ positiveAugPow G q) :
    x * y ∈ positiveAugPow G (p + q) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
      rcases hx with ⟨left, hleft, rfl⟩
      rcases hy with ⟨right, hright, rfl⟩
      apply Submodule.subset_span
      exact ⟨left ++ right, by simp [hleft, hright], deltaWord_append G left right⟩
  | zero_left y _ => simp
  | zero_right x _ => simp
  | add_left x y z _ _ _ hx hy =>
      simpa [add_mul] using Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy =>
      simpa [mul_add] using Submodule.add_mem _ hx hy
  | smul_left z x y _ _ hxy =>
      change (z • x) * y ∈ positiveAugPow G (p + q)
      rw [smul_mul_assoc]
      exact Submodule.smul_mem (positiveAugPow G (p + q)) z hxy
  | smul_right z x y _ _ hxy =>
      change x * (z • y) ∈ positiveAugPow G (p + q)
      rw [mul_smul_comm]
      exact Submodule.smul_mem (positiveAugPow G (p + q)) z hxy

theorem mul_mem_AugPow {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    {x y : ZG G} (hx : x ∈ AugPow G p) (hy : y ∈ AugPow G q) :
    x * y ∈ AugPow G (p + q) := by
  rw [AugPow_eq_positive G hp] at hx
  rw [AugPow_eq_positive G hq] at hy
  rw [AugPow_eq_positive G (by omega)]
  exact mul_mem_positiveAugPow G hx hy

theorem delta_mul_delta (a b : G) :
    delta G a * delta G b = delta G (a * b) - delta G a - delta G b := by
  calc
    delta G a * delta G b =
        MonoidAlgebra.single a 1 * MonoidAlgebra.single b 1 -
          MonoidAlgebra.single a 1 - MonoidAlgebra.single b 1 + 1 := by
            simp only [delta]
            noncomm_ring
    _ = MonoidAlgebra.single (a * b) 1 -
          MonoidAlgebra.single a 1 - MonoidAlgebra.single b 1 + 1 := by
            rw [MonoidAlgebra.single_mul_single]
            simp
    _ = delta G (a * b) - delta G a - delta G b := by
          simp only [delta]
          noncomm_ring

theorem basis_mul_delta (h g : G) :
    MonoidAlgebra.single h 1 * delta G g = delta G (h * g) - delta G h := by
  simp only [delta, mul_sub, mul_one, MonoidAlgebra.single_mul_single]
  abel

theorem delta_mul_basis (g h : G) :
    delta G g * MonoidAlgebra.single h 1 = delta G (g * h) - delta G h := by
  simp only [delta, sub_mul, one_mul, MonoidAlgebra.single_mul_single]
  abel

theorem basis_mul_deltaWord_mem (h : G) (word : List G) (hn : word.length ≠ 0) :
    MonoidAlgebra.single h 1 * deltaWord G word ∈ positiveAugPow G word.length := by
  cases word with
  | nil => simp at hn
  | cons g rest =>
      rw [deltaWord_cons, ← mul_assoc, basis_mul_delta, sub_mul,
        ← deltaWord_cons, ← deltaWord_cons]
      exact Submodule.sub_mem _
        (deltaWord_mem_positiveAugPow G ((h * g) :: rest))
        (deltaWord_mem_positiveAugPow G (h :: rest))

theorem basis_mul_mem_positiveAugPow (h : G) {n : ℕ} (hn : n ≠ 0)
    {x : ZG G} (hx : x ∈ positiveAugPow G n) :
    MonoidAlgebra.single h 1 * x ∈ positiveAugPow G n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨word, hlen, rfl⟩
      simpa [hlen] using basis_mul_deltaWord_mem G h word (hlen.trans_ne hn)
  | zero => simp
  | add x y _ _ hx hy => simpa [mul_add] using Submodule.add_mem _ hx hy
  | smul z x _ hx =>
      change MonoidAlgebra.single h 1 * (z • x) ∈ positiveAugPow G n
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ z hx

theorem deltaWord_mul_basis_mem (word : List G) (h : G) (hn : word.length ≠ 0) :
    deltaWord G word * MonoidAlgebra.single h 1 ∈ positiveAugPow G word.length := by
  induction word with
  | nil => simp at hn
  | cons g rest ih =>
      by_cases hrest : rest.length = 0
      · have : rest = [] := List.length_eq_zero_iff.mp hrest
        subst rest
        rw [deltaWord_cons, deltaWord_nil, mul_one, delta_mul_basis]
        have h₁ := deltaWord_mem_positiveAugPow G [g * h]
        have h₂ := deltaWord_mem_positiveAugPow G [h]
        simpa [deltaWord] using Submodule.sub_mem _ h₁ h₂
      · rw [deltaWord_cons, mul_assoc]
        have htail := ih hrest
        have hhead : delta G g ∈ positiveAugPow G 1 := by
          simpa [deltaWord] using deltaWord_mem_positiveAugPow G [g]
        have hmul := mul_mem_positiveAugPow G hhead htail
        simpa [Nat.add_comm] using hmul

theorem mul_basis_mem_positiveAugPow (h : G) {n : ℕ} (hn : n ≠ 0)
    {x : ZG G} (hx : x ∈ positiveAugPow G n) :
    x * MonoidAlgebra.single h 1 ∈ positiveAugPow G n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨word, hlen, rfl⟩
      simpa [hlen] using deltaWord_mul_basis_mem G word h (hlen.trans_ne hn)
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul] using Submodule.add_mem _ hx hy
  | smul z x _ hx =>
      change (z • x) * MonoidAlgebra.single h 1 ∈ positiveAugPow G n
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ z hx

/-- A positive augmentation power is closed under multiplication on the
left by an arbitrary group-ring element. -/
theorem mul_mem_positiveAugPow_of_right {n : ℕ} (hn : n ≠ 0)
    (x : ZG G) {y : ZG G} (hy : y ∈ positiveAugPow G n) :
    x * y ∈ positiveAugPow G n := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add g z x hg hx ih =>
      rw [add_mul]
      apply Submodule.add_mem _
      · have hb := basis_mul_mem_positiveAugPow G g hn hy
        have hs : Finsupp.single g z =
            z • (Finsupp.single g (1 : ℤ) : ZG G) := by
          ext h
          by_cases hgh : g = h <;> simp [hgh]
        rw [hs, smul_mul_assoc]
        exact Submodule.smul_mem (positiveAugPow G n) z hb
      · exact ih

/-- A positive augmentation power is closed under multiplication on the
right by an arbitrary group-ring element. -/
theorem mul_mem_positiveAugPow_of_left {n : ℕ} (hn : n ≠ 0)
    {x : ZG G} (hx : x ∈ positiveAugPow G n) (y : ZG G) :
    x * y ∈ positiveAugPow G n := by
  induction y using Finsupp.induction with
  | zero => simp
  | single_add g z y hg hy ih =>
      rw [mul_add]
      apply Submodule.add_mem _
      · have hb := mul_basis_mem_positiveAugPow G g hn hx
        have hs : Finsupp.single g z =
            z • (Finsupp.single g (1 : ℤ) : ZG G) := by
          ext h
          by_cases hgh : g = h <;> simp [hgh]
        rw [hs, mul_smul_comm]
        exact Submodule.smul_mem (positiveAugPow G n) z hb
      · exact ih

/-- Multiplication respects augmentation degrees also when one of the two
degrees is zero. -/
theorem mul_mem_AugPow_all {p q : ℕ} {x y : ZG G}
    (hx : x ∈ AugPow G p) (hy : y ∈ AugPow G q) :
    x * y ∈ AugPow G (p + q) := by
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q
      simp [AugPow]
    · rw [AugPow_eq_positive G hq] at hy
      rw [zero_add, AugPow_eq_positive G hq]
      exact mul_mem_positiveAugPow_of_right G hq x hy
  · by_cases hq : q = 0
    · subst q
      rw [AugPow_eq_positive G hp] at hx
      rw [add_zero, AugPow_eq_positive G hp]
      exact mul_mem_positiveAugPow_of_left G hp hx y
    · exact mul_mem_AugPow G hp hq hx hy

/-- Powers multiply the filtration degree by the exponent, including the
zero exponent. -/
theorem pow_mem_AugPow {w : ℕ} {x : ZG G} (hx : x ∈ AugPow G w) :
    ∀ n : ℕ, x ^ n ∈ AugPow G (w * n)
  | 0 => by simp [AugPow]
  | n + 1 => by
      rw [pow_succ, Nat.mul_succ]
      exact mul_mem_AugPow_all G (pow_mem_AugPow hx n) hx

theorem positiveAugPow_succ_le (n : ℕ) (hn : 1 ≤ n) :
    positiveAugPow G (n + 1) ≤ positiveAugPow G n := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨word, hlen, rfl⟩
      cases word with
      | nil => simp at hlen
      | cons a tail =>
          cases tail with
          | nil => simp at hlen; omega
          | cons b rest =>
              have hrest : rest.length + 1 = n := by simpa using hlen
              have h₁ : deltaWord G ((a * b) :: rest) ∈ positiveAugPow G n := by
                apply Submodule.subset_span
                exact ⟨(a * b) :: rest, by simp [hrest], rfl⟩
              have h₂ : deltaWord G (a :: rest) ∈ positiveAugPow G n := by
                apply Submodule.subset_span
                exact ⟨a :: rest, by simp [hrest], rfl⟩
              have h₃ : deltaWord G (b :: rest) ∈ positiveAugPow G n := by
                apply Submodule.subset_span
                exact ⟨b :: rest, by simp [hrest], rfl⟩
              rw [deltaWord_cons, deltaWord_cons, ← mul_assoc, delta_mul_delta, sub_mul, sub_mul,
                ← deltaWord_cons, ← deltaWord_cons, ← deltaWord_cons]
              exact Submodule.sub_mem _ (Submodule.sub_mem _ h₁ h₂) h₃
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul z x _ hx => exact Submodule.smul_mem _ z hx

theorem AugPow_succ_le (n : ℕ) (hn : 1 ≤ n) :
    AugPow G (n + 1) ≤ AugPow G n := by
  rw [AugPow_eq_positive G (by omega), AugPow_eq_positive G (by omega)]
  exact positiveAugPow_succ_le G n hn

theorem AugPow_antitone_of_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    AugPow G n ≤ AugPow G m := by
  induction hmn with
  | refl => exact le_rfl
  | @step n hmn ih =>
      exact (AugPow_succ_le G n (hm.trans hmn)).trans ih

theorem delta_mul (a b : G) :
    delta G (a * b) = delta G a + delta G b + delta G a * delta G b := by
  rw [delta_mul_delta]
  abel

theorem delta_inv (a : G) :
    delta G a⁻¹ = -(MonoidAlgebra.single a⁻¹ 1 * delta G a) := by
  simp [delta, mul_sub, MonoidAlgebra.one_def]

theorem delta_mul_mem_AugPow {n : ℕ} (hn : 1 ≤ n) {a b : G}
    (ha : delta G a ∈ AugPow G n) (hb : delta G b ∈ AugPow G n) :
    delta G (a * b) ∈ AugPow G n := by
  have hprod : delta G a * delta G b ∈ AugPow G (n + n) :=
    mul_mem_AugPow G (by omega) (by omega) ha hb
  have hprod' : delta G a * delta G b ∈ AugPow G n :=
    AugPow_antitone_of_pos G hn (Nat.le_add_right n n) hprod
  rw [delta_mul]
  exact Submodule.add_mem _ (Submodule.add_mem _ ha hb) hprod'

theorem delta_inv_mem_AugPow {n : ℕ} (hn : 1 ≤ n) {a : G}
    (ha : delta G a ∈ AugPow G n) : delta G a⁻¹ ∈ AugPow G n := by
  rw [AugPow_eq_positive G (by omega)] at ha ⊢
  rw [delta_inv]
  exact Submodule.neg_mem _ (basis_mul_mem_positiveAugPow G a⁻¹ (by omega) ha)

/-- The subgroup detected by the `n`-th augmentation power (`n ≥ 1`). -/
def dimensionSubgroup (n : ℕ) (hn : 1 ≤ n) : Subgroup G where
  carrier := {g | delta G g ∈ AugPow G n}
  one_mem' := by simp
  mul_mem' := delta_mul_mem_AugPow G hn
  inv_mem' := delta_inv_mem_AugPow G hn

/-- Membership in the fifth dimension subgroup, written in the form used by
Tahara's theorem: the augmentation difference `g - 1` belongs to `I⁵`. -/
def D5 (g : G) : Prop :=
  delta G g ∈ AugPow G 5

end

end Tahara
