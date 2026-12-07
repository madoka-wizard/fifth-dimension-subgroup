import Tahara.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Finite-sum identities for the index types used by the coordinate calculations. -/

namespace Tahara.CyclicCoordinates

theorem pi_single_apply_const {n : ℕ} {M : Type*} [Zero M]
    (a i : Fin n) (v : M) :
    (Pi.single (M := fun _ : Fin n => M) a v) i =
      if i = a then v else 0 := by
  classical
  by_cases h : i = a
  · subst i
    rw [Pi.single_eq_same]
    simp
  · rw [Pi.single_eq_of_ne h]
    simp [h]

def strictPairToIij {n : ℕ} (p : StrictPair n) : WeakTriple n :=
  WeakTriple.iij p.i p.j p.2

def strictPairToIjj {n : ℕ} (p : StrictPair n) : WeakTriple n :=
  WeakTriple.ijj p.i p.j p.2

def primeToWeak {n : ℕ} (q : PrimeTriple n) : WeakTriple n :=
  WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2

def doublePrimeToWeak {n : ℕ} (q : DoublePrimeTriple n) : WeakTriple n :=
  WeakTriple.mk q.i q.j q.k q.2.1 q.2.2.le

theorem strictPairToIij_injective {n : ℕ} :
    Function.Injective (@strictPairToIij n) := by
  intro p q h
  apply Subtype.ext
  have hi := congrArg WeakTriple.i h
  have hk := congrArg WeakTriple.k h
  exact Prod.ext hi hk

theorem strictPairToIjj_injective {n : ℕ} :
    Function.Injective (@strictPairToIjj n) := by
  intro p q h
  apply Subtype.ext
  have hi := congrArg WeakTriple.i h
  have hj := congrArg WeakTriple.j h
  exact Prod.ext hi hj

theorem primeToWeak_injective {n : ℕ} :
    Function.Injective (@primeToWeak n) := by
  intro p q h
  apply Subtype.ext
  have hi := congrArg WeakTriple.i h
  have hj := congrArg WeakTriple.j h
  have hk := congrArg WeakTriple.k h
  exact Prod.ext hi (Prod.ext hj hk)

theorem doublePrimeToWeak_injective {n : ℕ} :
    Function.Injective (@doublePrimeToWeak n) := by
  intro p q h
  apply Subtype.ext
  have hi := congrArg WeakTriple.i h
  have hj := congrArg WeakTriple.j h
  have hk := congrArg WeakTriple.k h
  exact Prod.ext hi (Prod.ext hj hk)

theorem sum_if_eq_of_injective {α β M : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid M]
    (f : α → β) (hf : Function.Injective f) (a : α) (v : α → M) :
    (∑ x, if f a = f x then v x else 0) = v a := by
  simp [hf.eq_iff]

theorem sum_dite_eq_sum_subtype {α M : Type*} [Fintype α]
    [AddCommMonoid M] (p : α → Prop) [DecidablePred p]
    (f : (x : α) → p x → M) :
    (∑ x, if h : p x then f x h else 0) =
      ∑ y : {x // p x}, f y y.2 := by
  classical
  calc
    (∑ x, if h : p x then f x h else 0) =
        ∑ x ∈ Finset.univ.filter p,
          (if h : p x then f x h else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : p x <;> simp [h]
    _ = ∑ y : {x // p x},
        (if h : p y then f y h else 0) := by
      apply Finset.sum_subtype
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [dif_pos y.2]

theorem sum_ite_eq_sum_subtype {α M : Type*} [Fintype α]
    [AddCommMonoid M] (p : α → Prop) [DecidablePred p]
    (f : α → M) :
    (∑ x, if p x then f x else 0) = ∑ y : {x // p x}, f y := by
  simpa using sum_dite_eq_sum_subtype p (fun x _ => f x)

theorem sum_strictPair_first {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (F : StrictPair n → M) :
    (∑ p : StrictPair n, if i = p.i then F p else 0) =
      ∑ h : Fin n, if hih : i < h then
        F (StrictPair.mk i h hih) else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype, sum_dite_eq_sum_subtype]
  let e : {p : StrictPair n // i = p.i} ≃ {h : Fin n // i < h} := {
    toFun := fun p => ⟨p.1.j, by simpa [p.2] using p.1.2⟩
    invFun := fun h => ⟨StrictPair.mk i h h.2, rfl⟩
    left_inv := fun p => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact p.2
      · rfl
    right_inv := fun h => by rfl }
  apply Fintype.sum_equiv e
  intro p
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · exact p.2.symm
  · rfl

theorem sum_strictPair_second {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (F : StrictPair n → M) :
    (∑ p : StrictPair n, if i = p.j then F p else 0) =
      ∑ h : Fin n, if hhi : h < i then
        F (StrictPair.mk h i hhi) else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype, sum_dite_eq_sum_subtype]
  let e : {p : StrictPair n // i = p.j} ≃ {h : Fin n // h < i} := {
    toFun := fun p => ⟨p.1.i, by simpa [p.2] using p.1.2⟩
    invFun := fun h => ⟨StrictPair.mk h i h.2, rfl⟩
    left_inv := fun p => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact p.2
    right_inv := fun h => by rfl }
  apply Fintype.sum_equiv e
  intro p
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact p.2.symm

end Tahara.CyclicCoordinates
