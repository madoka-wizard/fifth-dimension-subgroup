import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Finite word certificates

The collector and the later `psi` induction use literal finite lists of
integer-coefficient words.  Repeated words and zero coefficients are retained
until an interface explicitly asks for a `Finsupp`; this makes support bounds
stable under every construction.
-/

namespace Tahara

namespace Certificate

variable {Letter R A : Type*}

abbrev Word (Letter : Type*) := List Letter

abbrev Cert (Letter : Type*) := List (ℤ × Word Letter)

/-- Evaluation of a word in a possibly noncommutative ring. -/
def evalWord [Ring R] (letterValue : Letter → R) (word : Word Letter) : R :=
  (word.map letterValue).prod

/-- Evaluation of a certificate as a literal finite integer linear combination. -/
def eval [Ring R] (letterValue : Letter → R) (cert : Cert Letter) : R :=
  (cert.map fun term => term.1 • evalWord letterValue term.2).sum

/-- Every listed word (including words with coefficient zero) satisfies `P`. -/
def AllWords (P : Word Letter → Prop) (cert : Cert Letter) : Prop :=
  ∀ term ∈ cert, P term.2

/-- Weight of a word for a chosen weight on letters. -/
def weight (letterWeight : Letter → ℕ) (word : Word Letter) : ℕ :=
  (word.map letterWeight).sum

def MinWeight (letterWeight : Letter → ℕ) (n : ℕ) (cert : Cert Letter) : Prop :=
  AllWords (fun word => n ≤ weight letterWeight word) cert

@[simp]
theorem evalWord_nil [Ring R] (letterValue : Letter → R) :
    evalWord letterValue [] = 1 :=
  rfl

@[simp]
theorem evalWord_cons [Ring R] (letterValue : Letter → R) (x : Letter)
    (word : Word Letter) :
    evalWord letterValue (x :: word) = letterValue x * evalWord letterValue word :=
  rfl

/-- A1: evaluation turns concatenation of words into multiplication. -/
@[simp]
theorem evalWord_append [Ring R] (letterValue : Letter → R)
    (left right : Word Letter) :
    evalWord letterValue (left ++ right) =
      evalWord letterValue left * evalWord letterValue right := by
  simp [evalWord, List.map_append, List.prod_append]

/-- A1: word weights add under concatenation. -/
@[simp]
theorem weight_append (letterWeight : Letter → ℕ) (left right : Word Letter) :
    weight letterWeight (left ++ right) =
      weight letterWeight left + weight letterWeight right := by
  simp [weight, List.map_append, List.sum_append]

@[simp]
theorem eval_nil [Ring R] (letterValue : Letter → R) :
    eval letterValue [] = 0 :=
  rfl

@[simp]
theorem eval_cons [Ring R] (letterValue : Letter → R) (term : ℤ × Word Letter)
    (cert : Cert Letter) :
    eval letterValue (term :: cert) =
      term.1 • evalWord letterValue term.2 + eval letterValue cert :=
  rfl

/-- A2: certificate-list concatenation is addition. -/
@[simp]
theorem eval_append [Ring R] (letterValue : Letter → R) (left right : Cert Letter) :
    eval letterValue (left ++ right) = eval letterValue left + eval letterValue right := by
  simp [eval, List.map_append, List.sum_append]

/-- A2: concatenation preserves a termwise support property. -/
theorem allWords_append {P : Word Letter → Prop} {left right : Cert Letter} :
    AllWords P (left ++ right) ↔ AllWords P left ∧ AllWords P right := by
  constructor
  · intro h
    constructor
    · intro term hterm
      exact h term (List.mem_append_left right hterm)
    · intro term hterm
      exact h term (List.mem_append_right left hterm)
  · rintro ⟨hleft, hright⟩ term hterm
    rcases List.mem_append.mp hterm with hterm | hterm
    · exact hleft term hterm
    · exact hright term hterm

def scale (z : ℤ) (cert : Cert Letter) : Cert Letter :=
  cert.map fun term => (z * term.1, term.2)

/-- A3: scaling all coefficients scales the represented value. -/
@[simp]
theorem eval_scale [Ring R] (letterValue : Letter → R) (z : ℤ) (cert : Cert Letter) :
    eval letterValue (scale z cert) = z • eval letterValue cert := by
  induction cert with
  | nil => simp [scale]
  | cons term cert ih =>
      simp only [scale, List.map_cons, eval_cons]
      change (z * term.1) • evalWord letterValue term.2 +
          eval letterValue (scale z cert) =
        z • (term.1 • evalWord letterValue term.2 + eval letterValue cert)
      rw [ih, zsmul_add, mul_zsmul]

/-- A3: scaling coefficients does not change the listed words. -/
theorem allWords_scale {P : Word Letter → Prop} (z : ℤ) (cert : Cert Letter) :
    AllWords P (scale z cert) ↔ AllWords P cert := by
  constructor
  · intro h term hterm
    apply h (z * term.1, term.2)
    apply List.mem_map.mpr
    exact ⟨term, hterm, rfl⟩
  · intro h output houtput
    rcases List.mem_map.mp houtput with ⟨source, hsource, rfl⟩
    exact h source hsource

/-- Pairwise multiplication of two certificate lists. -/
def product (left right : Cert Letter) : Cert Letter :=
  left.flatMap fun a => right.map fun b => (a.1 * b.1, a.2 ++ b.2)

private theorem eval_product_row [Ring R] (letterValue : Letter → R)
    (a : ℤ × Word Letter) (right : Cert Letter) :
    eval letterValue (right.map fun b => (a.1 * b.1, a.2 ++ b.2)) =
      (a.1 • evalWord letterValue a.2) * eval letterValue right := by
  induction right with
  | nil => simp [eval]
  | cons b right ih =>
      simp only [List.map_cons, eval_cons, evalWord_append]
      rw [ih, mul_add, smul_mul_smul_comm, mul_smul]

/-- A4: pairwise certificate multiplication represents ring multiplication. -/
@[simp]
theorem eval_product [Ring R] (letterValue : Letter → R)
    (left right : Cert Letter) :
    eval letterValue (product left right) =
      eval letterValue left * eval letterValue right := by
  induction left with
  | nil => simp [product]
  | cons a left ih =>
      rw [product, List.flatMap_cons, eval_append, eval_product_row, eval_cons]
      change (a.1 • evalWord letterValue a.2) * eval letterValue right +
          eval letterValue (product left right) =
        (a.1 • evalWord letterValue a.2 + eval letterValue left) *
          eval letterValue right
      rw [ih, add_mul]

/-- A4: word-weight lower bounds add under certificate multiplication. -/
theorem minWeight_product (letterWeight : Letter → ℕ) {p q : ℕ}
    {left right : Cert Letter} (hleft : MinWeight letterWeight p left)
    (hright : MinWeight letterWeight q right) :
    MinWeight letterWeight (p + q) (product left right) := by
  intro term hterm
  simp only [product, List.mem_flatMap, List.mem_map] at hterm
  rcases hterm with ⟨a, ha, b, hb, rfl⟩
  have hpa := hleft a ha
  have hqb := hright b hb
  simpa [weight_append] using Nat.add_le_add hpa hqb

/-- Add fixed left and right word contexts to every certificate term. -/
def context (leftContext rightContext : Word Letter) (cert : Cert Letter) : Cert Letter :=
  cert.map fun term => (term.1, leftContext ++ term.2 ++ rightContext)

/-- A5: fixed contexts multiply the represented value on both sides. -/
@[simp]
theorem eval_context [Ring R] (letterValue : Letter → R)
    (leftContext rightContext : Word Letter) (cert : Cert Letter) :
    eval letterValue (context leftContext rightContext cert) =
      evalWord letterValue leftContext * eval letterValue cert *
        evalWord letterValue rightContext := by
  induction cert with
  | nil => simp [context]
  | cons term cert ih =>
      simp only [context, List.map_cons, eval_cons, evalWord_append]
      change term.1 • (evalWord letterValue leftContext *
          evalWord letterValue term.2 * evalWord letterValue rightContext) +
          eval letterValue (context leftContext rightContext cert) = _
      rw [ih]
      rw [mul_add, add_mul, mul_smul_comm]
      rw [smul_mul_assoc]

/-- A5: the minimum weight increases by the two context weights. -/
theorem minWeight_context (letterWeight : Letter → ℕ) {n : ℕ}
    (leftContext rightContext : Word Letter) {cert : Cert Letter}
    (hcert : MinWeight letterWeight n cert) :
    MinWeight letterWeight
      (weight letterWeight leftContext + n + weight letterWeight rightContext)
      (context leftContext rightContext cert) := by
  intro term hterm
  simp only [context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [weight_append]
  have hsourceWeight := hcert source hsource
  omega

/-- Replace every word by a certificate, retaining its original coefficient. -/
def bind (cert : Cert Letter) (replacement : Word Letter → Cert Letter) : Cert Letter :=
  cert.flatMap fun term => scale term.1 (replacement term.2)

/-- A6: substituting equal-value certificates preserves total evaluation. -/
theorem eval_bind [Ring R] (letterValue : Letter → R) (cert : Cert Letter)
    (replacement : Word Letter → Cert Letter)
    (hreplacement : ∀ term ∈ cert,
      eval letterValue (replacement term.2) = evalWord letterValue term.2) :
    eval letterValue (bind cert replacement) = eval letterValue cert := by
  induction cert with
  | nil => simp [bind]
  | cons term cert ih =>
      rw [bind, List.flatMap_cons, eval_append, eval_scale, eval_cons]
      rw [hreplacement term (by simp)]
      apply congrArg (term.1 • evalWord letterValue term.2 + ·)
      apply ih
      intro source hsource
      exact hreplacement source (by simp [hsource])

/-- A6 with a fixed right factor.  This is the form needed when every word
is first given the same suffix and is then collected independently. -/
theorem eval_bind_mul_right [Ring R] (letterValue : Letter → R)
    (cert : Cert Letter) (replacement : Word Letter → Cert Letter) (right : R)
    (hreplacement : ∀ term ∈ cert,
      eval letterValue (replacement term.2) =
        evalWord letterValue term.2 * right) :
    eval letterValue (bind cert replacement) = eval letterValue cert * right := by
  induction cert with
  | nil => simp [bind]
  | cons term cert ih =>
      rw [bind, List.flatMap_cons, eval_append, eval_scale, eval_cons,
        add_mul]
      rw [hreplacement term (by simp), smul_mul_assoc]
      apply congrArg (term.1 • (evalWord letterValue term.2 * right) + ·)
      apply ih
      intro source hsource
      exact hreplacement source (by simp [hsource])

/-- A6: a support property survives termwise substitution. -/
theorem allWords_bind {P : Word Letter → Prop} (cert : Cert Letter)
    (replacement : Word Letter → Cert Letter)
    (hreplacement : ∀ term ∈ cert, AllWords P (replacement term.2)) :
    AllWords P (bind cert replacement) := by
  intro output houtput
  simp only [bind, List.mem_flatMap] at houtput
  rcases houtput with ⟨source, hsource, hscaled⟩
  have hwords := (allWords_scale source.1 (replacement source.2)).mpr
    (hreplacement source hsource)
  exact hwords output hscaled

/-- A6, weight form: substitution that never lowers an input word's weight
preserves every lower bound carried by the outer certificate. -/
theorem minWeight_bind (letterWeight : Letter → ℕ) {n : ℕ}
    (cert : Cert Letter) (replacement : Word Letter → Cert Letter)
    (hcert : MinWeight letterWeight n cert)
    (hreplacement : ∀ term ∈ cert,
      MinWeight letterWeight (weight letterWeight term.2) (replacement term.2)) :
    MinWeight letterWeight n (bind cert replacement) := by
  change AllWords (fun word => n ≤ weight letterWeight word) (bind cert replacement)
  apply allWords_bind (P := fun word => n ≤ weight letterWeight word) cert replacement
  intro term hterm output houtput
  exact (hcert term hterm).trans ((hreplacement term hterm) output houtput)

/-- A6, contextual weight form: every replacement receives the weight of
its source word plus the same fixed lower bound `q`. -/
theorem minWeight_bind_add_right (letterWeight : Letter → ℕ) {n q : ℕ}
    (cert : Cert Letter) (replacement : Word Letter → Cert Letter)
    (hcert : MinWeight letterWeight n cert)
    (hreplacement : ∀ term ∈ cert,
      MinWeight letterWeight (weight letterWeight term.2 + q)
        (replacement term.2)) :
    MinWeight letterWeight (n + q) (bind cert replacement) := by
  change AllWords (fun word => n + q ≤ weight letterWeight word)
    (bind cert replacement)
  apply allWords_bind
    (P := fun word => n + q ≤ weight letterWeight word) cert replacement
  intro term hterm output houtput
  have hn := hcert term hterm
  have hr := hreplacement term hterm output houtput
  omega

section Combine

variable [DecidableEq (Word Letter)]

/-- Combine equal words into a finitely supported coefficient function. -/
noncomputable def combine (cert : Cert Letter) : Word Letter →₀ ℤ :=
  cert.foldr (fun term out => Finsupp.single term.2 term.1 + out) 0

/-- Evaluate a combined certificate. -/
def evalCombined [Ring R] (letterValue : Letter → R) (cert : Word Letter →₀ ℤ) : R :=
  cert.sum fun word coefficient => coefficient • evalWord letterValue word

omit [DecidableEq (Word Letter)] in
/-- A7: combining equal words preserves evaluation. -/
theorem evalCombined_combine [Ring R] (letterValue : Letter → R)
    (cert : Cert Letter) :
    evalCombined letterValue (combine cert) = eval letterValue cert := by
  induction cert with
  | nil => simp [combine, evalCombined, eval]
  | cons term cert ih =>
      rw [combine, List.foldr_cons, evalCombined, Finsupp.sum_add_index']
      · rw [Finsupp.sum_single_index]
        · change term.1 • evalWord letterValue term.2 +
              evalCombined letterValue (combine cert) = eval letterValue (term :: cert)
          rw [ih]
          rfl
        · simp
      · simp
      · intro word a b
        exact add_smul a b (evalWord letterValue word)

theorem combine_apply_eq_zero_of_not_mem {cert : Cert Letter} {word : Word Letter}
    (hword : ¬ ∃ coefficient, (coefficient, word) ∈ cert) :
    combine cert word = 0 := by
  induction cert with
  | nil => simp [combine]
  | cons term cert ih =>
      have hne : term.2 ≠ word := by
        intro heq
        apply hword
        rcases term with ⟨coefficient, sourceWord⟩
        simp only at heq
        subst sourceWord
        exact ⟨coefficient, by simp⟩
      have htail : ¬ ∃ coefficient, (coefficient, word) ∈ cert := by
        intro hex
        apply hword
        rcases hex with ⟨coefficient, hmem⟩
        exact ⟨coefficient, by simp [hmem]⟩
      rw [combine, List.foldr_cons, Finsupp.add_apply, Finsupp.single_apply]
      simp only [hne, if_false, zero_add]
      change combine cert word = 0
      exact ih htail

/-- A7: combination creates no new nonzero support word. -/
theorem mem_of_combine_ne_zero {cert : Cert Letter} {word : Word Letter}
    (hword : combine cert word ≠ 0) :
    ∃ coefficient, (coefficient, word) ∈ cert := by
  by_contra h
  exact hword (combine_apply_eq_zero_of_not_mem h)

end Combine

/-- The certificate value lies in a submodule if every listed summand does. -/
theorem eval_mem_submodule [Ring R] (letterValue : Letter → R)
    (S : Submodule ℤ R) (cert : Cert Letter)
    (hterm : ∀ term ∈ cert, term.1 • evalWord letterValue term.2 ∈ S) :
    eval letterValue cert ∈ S := by
  induction cert with
  | nil => exact S.zero_mem
  | cons term cert ih =>
      rw [eval_cons]
      apply S.add_mem
      · exact hterm term (by simp)
      · apply ih
        intro source hsource
        exact hterm source (by simp [hsource])

/-- A8: an additive homomorphism kills a certified remainder when it kills
every listed summand.  Membership in its domain is an explicit hypothesis. -/
theorem map_eval_eq_zero [Ring R] [AddGroup A] (letterValue : Letter → R)
    (S : Submodule ℤ R) (f : S →+ A) (cert : Cert Letter)
    (hterm : ∀ term ∈ cert, term.1 • evalWord letterValue term.2 ∈ S)
    (hkill : ∀ (term) (hmem : term ∈ cert),
      f ⟨term.1 • evalWord letterValue term.2, hterm term hmem⟩ = 0) :
    f ⟨eval letterValue cert, eval_mem_submodule letterValue S cert hterm⟩ = 0 := by
  induction cert with
  | nil => exact f.map_zero
  | cons term cert ih =>
      have hhead : term.1 • evalWord letterValue term.2 ∈ S := hterm term (by simp)
      have htail : ∀ source ∈ cert,
          source.1 • evalWord letterValue source.2 ∈ S := by
        intro source hsource
        exact hterm source (by simp [hsource])
      have hkillHead : f ⟨term.1 • evalWord letterValue term.2, hhead⟩ = 0 := by
        exact hkill term (by simp)
      have hkillTail : ∀ (source) (hsource : source ∈ cert),
          f ⟨source.1 • evalWord letterValue source.2, htail source hsource⟩ = 0 := by
        intro source hsource
        simpa only using hkill source (by simp [hsource])
      have hi := ih htail hkillTail
      change f (⟨term.1 • evalWord letterValue term.2, hhead⟩ +
        ⟨eval letterValue cert, eval_mem_submodule letterValue S cert htail⟩) = 0
      rw [map_add, hkillHead, hi, zero_add]

end Certificate

end Tahara
