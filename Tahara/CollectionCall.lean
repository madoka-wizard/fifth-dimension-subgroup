import Mathlib.Data.List.Count
import Mathlib.Data.Prod.Lex
import Mathlib.Order.RelClasses

/-!
# The well-founded call relation for collection

For a fixed active letter `j`, calls are measured lexicographically by

1. the number of occurrences of `j`, and
2. the number of letters before its first occurrence.

The lemmas below are the purely combinatorial B5 and B7--B12.  Correction
words may grow arbitrarily; only the two stated components control recursion.
-/

namespace Tahara

namespace CollectionCall

variable {Letter : Type*} [DecidableEq Letter]

/-- Length before the first occurrence of `active`, or the whole length when
there is no occurrence. -/
def prefixBefore (active : Letter) : List Letter → ℕ
  | [] => 0
  | x :: xs => if x = active then 0 else prefixBefore active xs + 1

@[simp]
theorem prefixBefore_nil (active : Letter) : prefixBefore active [] = 0 :=
  rfl

@[simp]
theorem prefixBefore_cons_self (active : Letter) (xs : List Letter) :
    prefixBefore active (active :: xs) = 0 := by
  simp [prefixBefore]

@[simp]
theorem prefixBefore_cons_of_ne (active x : Letter) (xs : List Letter)
    (hx : x ≠ active) :
    prefixBefore active (x :: xs) = prefixBefore active xs + 1 := by
  simp [prefixBefore, hx]

theorem prefixBefore_append_of_not_mem (active : Letter) {left right : List Letter}
    (hleft : active ∉ left) :
    prefixBefore active (left ++ right) = left.length + prefixBefore active right := by
  induction left with
  | nil => simp
  | cons x left ih =>
      have hx : x ≠ active := by
        intro h
        apply hleft
        simp [h]
      have htail : active ∉ left := by
        intro h
        exact hleft (by simp [h])
      simp [hx, ih htail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The two-component call rank. -/
def rank (active : Letter) (word : List Letter) : ℕ × ℕ :=
  (word.count active, prefixBefore active word)

/-- Pullback of strict lexicographic order on the two rank components. -/
def LT (active : Letter) : List Letter → List Letter → Prop :=
  InvImage (Prod.Lex (· < ·) (· < ·)) (rank active)

/-- B5: every chain of recursive calls terminates. -/
theorem wellFounded (active : Letter) : WellFounded (LT active) :=
  InvImage.wf (rank active) (wellFounded_lt.prod_lex wellFounded_lt)

theorem rank_inverted_pair (active i : Letter) {u v : List Letter}
    (hu : active ∉ u) (hi : i ≠ active) :
    rank active (u ++ i :: active :: v) =
      (v.count active + 1, u.length + 1) := by
  have hcountU : u.count active = 0 := List.count_eq_zero_of_not_mem hu
  simp [rank, List.count_append, hcountU, hi,
    prefixBefore_append_of_not_mem active hu, prefixBefore, Nat.add_left_comm]

theorem rank_swapped_pair (active i : Letter) {u v : List Letter}
    (hu : active ∉ u) (hi : i ≠ active) :
    rank active (u ++ active :: i :: v) =
      (v.count active + 1, u.length) := by
  have hcountU : u.count active = 0 := List.count_eq_zero_of_not_mem hu
  simp [rank, List.count_append, hcountU, hi,
    prefixBefore_append_of_not_mem active hu, Nat.add_left_comm]

theorem rank_no_active_context (active : Letter) {u t v : List Letter}
    (hu : active ∉ u) (ht : active ∉ t) :
    (u ++ t ++ v).count active = v.count active := by
  have hcountU : u.count active = 0 := List.count_eq_zero_of_not_mem hu
  have hcountT : t.count active = 0 := List.count_eq_zero_of_not_mem ht
  simp [List.count_append, hcountU, hcountT]

/-- B6: locate the letter immediately before the first active occurrence. -/
theorem locate_first_active (active head : Letter) (tail : List Letter)
    (hmem : active ∈ head :: tail) (hhead : head ≠ active) :
    ∃ u i v, active ∉ u ∧ i ≠ active ∧
      head :: tail = u ++ i :: active :: v := by
  induction tail generalizing head with
  | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact False.elim (hhead hmem.symm)
  | cons next tail ih =>
      by_cases hnext : next = active
      · subst next
        exact ⟨[], head, tail, by simp, hhead, by simp⟩
      · have htail : active ∈ next :: tail := by
          exact (List.mem_cons.mp hmem).resolve_left hhead.symm
        rcases ih next htail hnext with ⟨u, i, v, hu, hi, hword⟩
        refine ⟨head :: u, i, v, ?_, hi, ?_⟩
        · simp [hhead.symm, hu]
        · simp [hword]

/-- If all ambient letters are at least the active one, the offending letter
located by B6 is strictly later. -/
theorem located_letter_gt [LinearOrder Letter] (active head : Letter)
    (tail : List Letter) (hmem : active ∈ head :: tail) (hhead : head ≠ active)
    (hlower : ∀ x ∈ head :: tail, active ≤ x) :
    ∃ u i v, active ∉ u ∧ active < i ∧
      head :: tail = u ++ i :: active :: v := by
  rcases locate_first_active active head tail hmem hhead with
    ⟨u, i, v, hu, hi, hword⟩
  refine ⟨u, i, v, hu, ?_, hword⟩
  have himem : i ∈ head :: tail := by
    rw [hword]
    simp
  exact lt_of_le_of_ne (hlower i himem) hi.symm

/-- B7: the swapped branch moves the first active letter one place left. -/
theorem swapped (active i : Letter) {u v : List Letter}
    (hu : active ∉ u) (hi : i ≠ active) :
    LT active (u ++ active :: i :: v) (u ++ i :: active :: v) := by
  change Prod.Lex (· < ·) (· < ·)
    (rank active (u ++ active :: i :: v)) (rank active (u ++ i :: active :: v))
  rw [rank_swapped_pair active i hu hi, rank_inverted_pair active i hu hi]
  apply Prod.Lex.right
  omega

/-- B8: removing the active letter and inserting a correction with no active
letter strictly lowers the first rank component. -/
theorem drop_to_correction (active i : Letter) {u t v : List Letter}
    (hu : active ∉ u) (hi : i ≠ active) (ht : active ∉ t) :
    LT active (u ++ t ++ v) (u ++ i :: active :: v) := by
  change Prod.Lex (· < ·) (· < ·)
    (rank active (u ++ t ++ v)) (rank active (u ++ i :: active :: v))
  rw [rank_inverted_pair active i hu hi]
  apply Prod.Lex.left
  change (u ++ t ++ v).count active < v.count active + 1
  rw [rank_no_active_context active hu ht]
  omega

/-- B9: the branch retaining `i` but dropping the active letter decreases. -/
theorem drop_after_i (active i : Letter) {u t v : List Letter}
    (hu : active ∉ u) (hi : i ≠ active) (ht : active ∉ t) :
    LT active (u ++ i :: (t ++ v)) (u ++ i :: active :: v) := by
  change Prod.Lex (· < ·) (· < ·)
    (rank active (u ++ i :: (t ++ v))) (rank active (u ++ i :: active :: v))
  rw [rank_inverted_pair active i hu hi]
  apply Prod.Lex.left
  change (u ++ i :: (t ++ v)).count active < v.count active + 1
  have hui : active ∉ u ++ [i] := by simp [hu, hi.symm]
  rw [show u ++ i :: (t ++ v) = (u ++ [i]) ++ t ++ v by simp]
  rw [rank_no_active_context active hui ht]
  omega

/-- B10: a correction after the moved active letter preserves its count and
decreases the first-occurrence prefix. -/
theorem retain_with_correction (active i : Letter) {u t v : List Letter}
    (hu : active ∉ u) (hi : i ≠ active) (ht : active ∉ t) :
    LT active (u ++ active :: (t ++ v)) (u ++ i :: active :: v) := by
  change Prod.Lex (· < ·) (· < ·)
    (rank active (u ++ active :: (t ++ v))) (rank active (u ++ i :: active :: v))
  rw [rank_inverted_pair active i hu hi]
  have hcountU : u.count active = 0 := List.count_eq_zero_of_not_mem hu
  have hcountT : t.count active = 0 := List.count_eq_zero_of_not_mem ht
  change Prod.Lex (· < ·) (· < ·)
    (rank active (u ++ active :: (t ++ v))) (v.count active + 1, u.length + 1)
  rw [rank]
  simp [List.count_append, hcountU, hcountT,
    prefixBefore_append_of_not_mem active hu]
  apply Prod.Lex.right
  omega

/-- B11: the longest retaining correction branch has the same decrease. -/
theorem retain_i_with_correction (active i : Letter) {u t v : List Letter}
    (hu : active ∉ u) (hi : i ≠ active) (ht : active ∉ t) :
    LT active (u ++ active :: i :: (t ++ v)) (u ++ i :: active :: v) := by
  change Prod.Lex (· < ·) (· < ·)
    (rank active (u ++ active :: i :: (t ++ v)))
      (rank active (u ++ i :: active :: v))
  rw [rank_inverted_pair active i hu hi]
  have hcountU : u.count active = 0 := List.count_eq_zero_of_not_mem hu
  have hcountT : t.count active = 0 := List.count_eq_zero_of_not_mem ht
  change Prod.Lex (· < ·) (· < ·)
    (rank active (u ++ active :: i :: (t ++ v))) (v.count active + 1, u.length + 1)
  rw [rank]
  simp [List.count_append, hcountU, hcountT, hi,
    prefixBefore_append_of_not_mem active hu]
  apply Prod.Lex.right
  omega

/-- B12: recursively collecting the suffix of a leading active letter drops
one occurrence, independently of its new prefix length. -/
theorem leading_suffix (active : Letter) (v : List Letter) :
    LT active v (active :: v) := by
  change Prod.Lex (· < ·) (· < ·) (rank active v) (rank active (active :: v))
  rw [rank]
  apply Prod.Lex.left
  simp

/-- Well-founded induction exposed in the orientation used by the collector. -/
theorem induction (active : Letter) {P : List Letter → Prop}
    (step : ∀ word, (∀ smaller, LT active smaller word → P smaller) → P word) :
    ∀ word, P word := by
  intro word
  exact (wellFounded active).induction word step

end CollectionCall

end Tahara
