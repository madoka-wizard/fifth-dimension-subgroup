import Tahara.Psi

/-!
# Completeness of Tahara's degree-three presentation

This file proves H21--H23: the descended coordinate map and the descended
basis map are inverse, and consequently the seven explicit relation
families generate the full kernel of `Phi`.
-/

namespace Tahara

variable {G : Type*} [Group G]

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

theorem orderedWord_weight_eq_three
    (word : List (CollectionLetter C D)) (hordered : OrderedWord word)
    (hweight : Certificate.weight (collectionLetterWeight C D) word = 3) :
    (∃ i j k : Fin C.s, i ≤ j ∧ j ≤ k ∧ word = [.x i, .x j, .x k]) ∨
      (∃ i : Fin C.s, ∃ k : Fin C.t, word = [.x i, .y k]) ∨
      ∃ l : Fin C.r, word = [.z l] := by
  cases word with
  | nil => simp [Certificate.weight] at hweight
  | cons head tail =>
      have hsum : collectionLetterWeight C D head +
          Certificate.weight (collectionLetterWeight C D) tail = 3 := by
        simpa [Certificate.weight] using hweight
      have htailOrdered : OrderedWord tail :=
        (List.pairwise_cons.mp hordered).2
      cases head with
      | x i =>
          have htail : Certificate.weight
              (collectionLetterWeight C D) tail = 2 := by
            simp [collectionLetterWeight] at hsum
            omega
          rcases orderedWord_weight_eq_two C D tail htailOrdered htail with
            hxx | hy
          · obtain ⟨j, k, hjk, rfl⟩ := hxx
            have hijLetter :
                (BasicLetter.x i : CollectionLetter C D) ≤ .x j :=
              (List.pairwise_cons.mp hordered).1 (.x j) (by simp)
            have hij : i ≤ j := by
              change (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val ≤
                (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val at hijLetter
              simpa using hijLetter
            exact Or.inl ⟨i, j, k, hij, hjk, rfl⟩
          · obtain ⟨k, rfl⟩ := hy
            exact Or.inr (Or.inl ⟨i, k, rfl⟩)
      | y k =>
          have htail : Certificate.weight
              (collectionLetterWeight C D) tail = 1 := by
            simp [collectionLetterWeight] at hsum
            omega
          obtain ⟨i, rfl⟩ :=
            (weight_eq_one_iff_singleton_x C D tail).mp htail
          have hyx : (BasicLetter.y k : CollectionLetter C D) ≤ .x i :=
            (List.pairwise_cons.mp hordered).1 (.x i) (by simp)
          have hxy : (BasicLetter.x i : CollectionLetter C D) < .y k :=
            collectionLetter_lt_of_weight_lt C D (by
              simp [collectionLetterWeight])
          exact (not_lt_of_ge hyx hxy).elim
      | z l =>
          have htail : Certificate.weight
              (collectionLetterWeight C D) tail = 0 := by
            simp [collectionLetterWeight] at hsum
            omega
          have hnil := (weight_eq_zero_iff_nil C D tail).mp htail
          subst tail
          exact Or.inr (Or.inr ⟨l, rfl⟩)
      | central m => simp [collectionLetterWeight] at hsum; omega

theorem orderedWord_weight_eq_four
    (word : List (CollectionLetter C D)) (hordered : OrderedWord word)
    (hweight : Certificate.weight (collectionLetterWeight C D) word = 4) :
    (∃ i j k l : Fin C.s, i ≤ j ∧ j ≤ k ∧ k ≤ l ∧
        word = [.x i, .x j, .x k, .x l]) ∨
      (∃ i j : Fin C.s, ∃ k : Fin C.t, i ≤ j ∧
        word = [.x i, .x j, .y k]) ∨
      (∃ i : Fin C.s, ∃ l : Fin C.r, word = [.x i, .z l]) ∨
      (∃ k l : Fin C.t, k ≤ l ∧ word = [.y k, .y l]) ∨
      ∃ m : Fin D.q, word = [.central m] := by
  cases word with
  | nil => simp [Certificate.weight] at hweight
  | cons head tail =>
      have hsum : collectionLetterWeight C D head +
          Certificate.weight (collectionLetterWeight C D) tail = 4 := by
        simpa [Certificate.weight] using hweight
      have htailOrdered : OrderedWord tail :=
        (List.pairwise_cons.mp hordered).2
      cases head with
      | x i =>
          have htail : Certificate.weight
              (collectionLetterWeight C D) tail = 3 := by
            simp [collectionLetterWeight] at hsum
            omega
          rcases orderedWord_weight_eq_three C D tail htailOrdered htail with
            hxxx | hxy | hz
          · obtain ⟨j, k, l, hjk, hkl, rfl⟩ := hxxx
            have hijLetter :
                (BasicLetter.x i : CollectionLetter C D) ≤ .x j :=
              (List.pairwise_cons.mp hordered).1 (.x j) (by simp)
            have hij : i ≤ j := by
              change (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val ≤
                (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val at hijLetter
              simpa using hijLetter
            exact Or.inl ⟨i, j, k, l, hij, hjk, hkl, rfl⟩
          · obtain ⟨j, k, rfl⟩ := hxy
            have hijLetter :
                (BasicLetter.x i : CollectionLetter C D) ≤ .x j :=
              (List.pairwise_cons.mp hordered).1 (.x j) (by simp)
            have hij : i ≤ j := by
              change (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val ≤
                (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val at hijLetter
              simpa using hijLetter
            exact Or.inr (Or.inl ⟨i, j, k, hij, rfl⟩)
          · obtain ⟨l, rfl⟩ := hz
            exact Or.inr (Or.inr (Or.inl ⟨i, l, rfl⟩))
      | y k =>
          have htail : Certificate.weight
              (collectionLetterWeight C D) tail = 2 := by
            simp [collectionLetterWeight] at hsum
            omega
          rcases orderedWord_weight_eq_two C D tail htailOrdered htail with
            hxx | hy
          · obtain ⟨i, j, _hij, rfl⟩ := hxx
            have hyx : (BasicLetter.y k : CollectionLetter C D) ≤ .x i :=
              (List.pairwise_cons.mp hordered).1 (.x i) (by simp)
            have hxy : (BasicLetter.x i : CollectionLetter C D) < .y k :=
              collectionLetter_lt_of_weight_lt C D (by
                simp [collectionLetterWeight])
            exact (not_lt_of_ge hyx hxy).elim
          · obtain ⟨l, rfl⟩ := hy
            have hklLetter :
                (BasicLetter.y k : CollectionLetter C D) ≤ .y l :=
              (List.pairwise_cons.mp hordered).1 (.y l) (by simp)
            have hkl : k ≤ l := by
              change (BasicLetter.finEquiv C.s C.t C.r D.q (.y k)).val ≤
                (BasicLetter.finEquiv C.s C.t C.r D.q (.y l)).val at hklLetter
              simpa using hklLetter
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, l, hkl, rfl⟩)))
      | z l =>
          have htail : Certificate.weight
              (collectionLetterWeight C D) tail = 1 := by
            simp [collectionLetterWeight] at hsum
            omega
          obtain ⟨i, rfl⟩ :=
            (weight_eq_one_iff_singleton_x C D tail).mp htail
          have hzx : (BasicLetter.z l : CollectionLetter C D) ≤ .x i :=
            (List.pairwise_cons.mp hordered).1 (.x i) (by simp)
          have hxz : (BasicLetter.x i : CollectionLetter C D) < .z l :=
            collectionLetter_lt_of_weight_lt C D (by
              simp [collectionLetterWeight])
          exact (not_lt_of_ge hzx hxz).elim
      | central m =>
          have htail : Certificate.weight
              (collectionLetterWeight C D) tail = 0 := by
            simp [collectionLetterWeight] at hsum
            omega
          have hnil := (weight_eq_zero_iff_nil C D tail).mp htail
          subst tail
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, rfl⟩)))

/-- The coordinate attached to an ordered word maps back to the same class
in `I³/I⁵`. -/
theorem descendedPhi_expectedWord (hclass : gamma G 5 = ⊥)
    (word : List (CollectionLetter C D)) (hordered : OrderedWord word)
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D) word) :
    descendedPhi C D hclass (expectedWord C D word) =
      (I5InI3 G).mkQ (orderedWordI3 C D word hweight) := by
  by_cases hfive : 5 ≤ Certificate.weight
      (collectionLetterWeight C D) word
  · rw [expectedWord_eq_zero_of_weight_ge_five C D word hfive, map_zero]
    symm
    apply (Submodule.Quotient.mk_eq_zero (I5InI3 G)).2
    exact AugPow_antitone_of_pos G (by omega : 1 ≤ 5) hfive
      (evalWord_mem_AugPow_weight C D word)
  · have hsmall : Certificate.weight
        (collectionLetterWeight C D) word = 3 ∨
        Certificate.weight (collectionLetterWeight C D) word = 4 := by
      omega
    rcases hsmall with hthree | hfour
    · rcases orderedWord_weight_eq_three C D word hordered hthree with
        hxxx | hxy | hz
      · obtain ⟨i, j, k, hij, hjk, rfl⟩ := hxxx
        rw [expectedWord_cubic C D i j k hij hjk]
        change descendedPhi C D hclass
            ((relationSubmodule C D).mkQ
              (CoordinateModule.cubicUnit C D
                (WeakTriple.mk i j k hij hjk))) = _
        rw [descendedPhi_mkQ, Phi_cubicUnit]
        unfold cubicImage quotient35Of
        apply congrArg
        apply Subtype.ext
        simp [orderedWordI3, Certificate.evalWord, collectionLetterValue,
          mul_assoc, WeakTriple.mk, WeakTriple.i, WeakTriple.j, WeakTriple.k]
      · obtain ⟨i, k, rfl⟩ := hxy
        rw [expectedWord_mixed]
        change descendedPhi C D hclass
            ((relationSubmodule C D).mkQ
              (CoordinateModule.mixedUnit C D i k)) = _
        rw [descendedPhi_mkQ, Phi_mixedUnit]
        unfold mixedImage quotient35Of
        apply congrArg
        apply Subtype.ext
        simp [orderedWordI3, Certificate.evalWord, collectionLetterValue]
      · obtain ⟨l, rfl⟩ := hz
        rw [expectedWord_freeZ]
        change descendedPhi C D hclass
            ((relationSubmodule C D).mkQ
              (CoordinateModule.freeZUnit C D l)) = _
        rw [descendedPhi_mkQ, Phi_freeZUnit]
        unfold freeZImage quotient35Of
        apply congrArg
        apply Subtype.ext
        simp [orderedWordI3, Certificate.evalWord, collectionLetterValue]
    · rcases orderedWord_weight_eq_four C D word hordered hfour with
        hxxxx | hxxy | hxz | hyy | hc
      · obtain ⟨i, j, k, l, hij, hjk, hkl, rfl⟩ := hxxxx
        rw [expectedWord_quartic C D i j k l hij hjk hkl]
        change descendedPhi C D hclass
            ((relationSubmodule C D).mkQ
              (CoordinateModule.quarticUnit C D
                (WeakQuadruple.mk i j k l hij hjk hkl))) = _
        rw [descendedPhi_mkQ, Phi_quarticUnit]
        unfold quarticImage quotient35Of
        apply congrArg
        apply Subtype.ext
        simp [orderedWordI3, Certificate.evalWord, collectionLetterValue,
          mul_assoc, WeakQuadruple.mk, WeakQuadruple.i, WeakQuadruple.j,
          WeakQuadruple.k, WeakQuadruple.l]
      · obtain ⟨i, j, k, hij, rfl⟩ := hxxy
        rw [expectedWord_xxy C D i j k hij]
        change descendedPhi C D hclass
            ((relationSubmodule C D).mkQ
              (CoordinateModule.xxyUnit C D (WeakPair.mk i j hij) k)) = _
        rw [descendedPhi_mkQ, Phi_xxyUnit]
        unfold xxyImage quotient35Of
        apply congrArg
        apply Subtype.ext
        simp [orderedWordI3, Certificate.evalWord, collectionLetterValue,
          mul_assoc, WeakPair.mk, WeakPair.i, WeakPair.j]
      · obtain ⟨i, l, rfl⟩ := hxz
        rw [expectedWord_xz]
        change descendedPhi C D hclass
            ((relationSubmodule C D).mkQ
              (CoordinateModule.xzUnit C D i l)) = _
        rw [descendedPhi_mkQ, Phi_xzUnit]
        unfold xzImage quotient35Of
        apply congrArg
        apply Subtype.ext
        simp [orderedWordI3, Certificate.evalWord, collectionLetterValue]
      · obtain ⟨k, l, hkl, rfl⟩ := hyy
        rw [expectedWord_yy C D k l hkl]
        change descendedPhi C D hclass
            ((relationSubmodule C D).mkQ
              (CoordinateModule.yyUnit C D (WeakPair.mk k l hkl))) = _
        rw [descendedPhi_mkQ, Phi_yyUnit]
        unfold yyImage quotient35Of
        apply congrArg
        apply Subtype.ext
        simp [orderedWordI3, Certificate.evalWord, collectionLetterValue,
          WeakPair.mk, WeakPair.i, WeakPair.j]
      · obtain ⟨m, rfl⟩ := hc
        rw [expectedWord_central]
        change descendedPhi C D hclass
            ((relationSubmodule C D).mkQ
              (CoordinateModule.centralElement C D (D.generator m))) = _
        rw [descendedPhi_mkQ, Phi_centralElement]
        rw [centralImageHom_apply]
        unfold quotient35Of
        apply congrArg
        apply Subtype.ext
        simp [orderedWordI3, Certificate.evalWord, collectionLetterValue]

/-- H21 on one ordered coordinate word. -/
theorem descendedPsi_descendedPhi_expectedWord
    (hclass : gamma G 5 = ⊥)
    (word : List (CollectionLetter C D)) (hordered : OrderedWord word)
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D) word) :
    descendedPsi C D hclass
        (descendedPhi C D hclass (expectedWord C D word)) =
      expectedWord C D word := by
  rw [descendedPhi_expectedWord C D hclass word hordered hweight,
    descendedPsi_mkQ, psi_orderedWord C D hclass word hordered]

@[simp]
theorem descendedPsi_descendedPhi_cubicUnit
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s) :
    descendedPsi C D hclass
        (descendedPhi C D hclass
          ((relationSubmodule C D).mkQ
            (CoordinateModule.cubicUnit C D q))) =
      (relationSubmodule C D).mkQ
        (CoordinateModule.cubicUnit C D q) := by
  simpa [expectedWord_cubic C D q.i q.j q.k q.2.1 q.2.2,
    relationClass] using
    descendedPsi_descendedPhi_expectedWord C D hclass
      [.x q.i, .x q.j, .x q.k]
      (by
        have hij : (BasicLetter.x q.i : CollectionLetter C D) ≤ .x q.j := by
          change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
            (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
          simpa using q.2.1
        have hjk : (BasicLetter.x q.j : CollectionLetter C D) ≤ .x q.k := by
          change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
            (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
          simpa using q.2.2
        simpa [OrderedWord] using And.intro (And.intro hij (hij.trans hjk)) hjk)
      (by simp [Certificate.weight, collectionLetterWeight])

@[simp]
theorem descendedPsi_descendedPhi_mixedUnit
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) (k : Fin C.t) :
    descendedPsi C D hclass
        (descendedPhi C D hclass
          ((relationSubmodule C D).mkQ
            (CoordinateModule.mixedUnit C D i k))) =
      (relationSubmodule C D).mkQ
        (CoordinateModule.mixedUnit C D i k) := by
  simpa [expectedWord_mixed, relationClass] using
    descendedPsi_descendedPhi_expectedWord C D hclass
      [.x i, .y k]
      (by
        simpa [OrderedWord] using
          (collectionLetter_lt_of_weight_lt C D (a := .x i) (b := .y k)
            (by simp [collectionLetterWeight])).le)
      (by simp [Certificate.weight, collectionLetterWeight])

@[simp]
theorem descendedPsi_descendedPhi_freeZUnit
    (hclass : gamma G 5 = ⊥) (l : Fin C.r) :
    descendedPsi C D hclass
        (descendedPhi C D hclass
          ((relationSubmodule C D).mkQ
            (CoordinateModule.freeZUnit C D l))) =
      (relationSubmodule C D).mkQ
        (CoordinateModule.freeZUnit C D l) := by
  simpa [expectedWord_freeZ, relationClass] using
    descendedPsi_descendedPhi_expectedWord C D hclass
      [.z l] (by simp [OrderedWord])
      (by simp [Certificate.weight, collectionLetterWeight])

@[simp]
theorem descendedPsi_descendedPhi_quarticUnit
    (hclass : gamma G 5 = ⊥) (q : WeakQuadruple C.s) :
    descendedPsi C D hclass
        (descendedPhi C D hclass
          ((relationSubmodule C D).mkQ
            (CoordinateModule.quarticUnit C D q))) =
      (relationSubmodule C D).mkQ
        (CoordinateModule.quarticUnit C D q) := by
  simpa [expectedWord_quartic C D q.i q.j q.k q.l
      q.2.1 q.2.2.1 q.2.2.2, relationClass] using
    descendedPsi_descendedPhi_expectedWord C D hclass
      [.x q.i, .x q.j, .x q.k, .x q.l]
      (by
        have hij : (BasicLetter.x q.i : CollectionLetter C D) ≤ .x q.j := by
          change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
            (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
          simpa using q.2.1
        have hjk : (BasicLetter.x q.j : CollectionLetter C D) ≤ .x q.k := by
          change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
            (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
          simpa using q.2.2.1
        have hkl : (BasicLetter.x q.k : CollectionLetter C D) ≤ .x q.l := by
          change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val ≤
            (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.l)).val
          simpa using q.2.2.2
        simpa [OrderedWord] using
          And.intro
            (And.intro hij (And.intro (hij.trans hjk) (hij.trans (hjk.trans hkl))))
            (And.intro (And.intro hjk (hjk.trans hkl)) hkl))
      (by simp [Certificate.weight, collectionLetterWeight])

@[simp]
theorem descendedPsi_descendedPhi_xxyUnit
    (hclass : gamma G 5 = ⊥) (p : WeakPair C.s) (k : Fin C.t) :
    descendedPsi C D hclass
        (descendedPhi C D hclass
          ((relationSubmodule C D).mkQ
            (CoordinateModule.xxyUnit C D p k))) =
      (relationSubmodule C D).mkQ
        (CoordinateModule.xxyUnit C D p k) := by
  simpa [expectedWord_xxy C D p.i p.j k p.2, relationClass] using
    descendedPsi_descendedPhi_expectedWord C D hclass
      [.x p.i, .x p.j, .y k]
      (by
        have hij : (BasicLetter.x p.i : CollectionLetter C D) ≤ .x p.j := by
          change (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.i)).val ≤
            (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.j)).val
          simpa using p.2
        have hiy := (collectionLetter_lt_of_weight_lt C D
          (a := (BasicLetter.x p.i : CollectionLetter C D)) (b := .y k)
          (by simp [collectionLetterWeight])).le
        have hjy := (collectionLetter_lt_of_weight_lt C D
          (a := (BasicLetter.x p.j : CollectionLetter C D)) (b := .y k)
          (by simp [collectionLetterWeight])).le
        simpa [OrderedWord] using And.intro (And.intro hij hiy) hjy)
      (by simp [Certificate.weight, collectionLetterWeight])

@[simp]
theorem descendedPsi_descendedPhi_xzUnit
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) (l : Fin C.r) :
    descendedPsi C D hclass
        (descendedPhi C D hclass
          ((relationSubmodule C D).mkQ
            (CoordinateModule.xzUnit C D i l))) =
      (relationSubmodule C D).mkQ
        (CoordinateModule.xzUnit C D i l) := by
  simpa [expectedWord_xz, relationClass] using
    descendedPsi_descendedPhi_expectedWord C D hclass
      [.x i, .z l]
      (by
        simpa [OrderedWord] using
          (collectionLetter_lt_of_weight_lt C D (a := .x i) (b := .z l)
            (by simp [collectionLetterWeight])).le)
      (by simp [Certificate.weight, collectionLetterWeight])

@[simp]
theorem descendedPsi_descendedPhi_yyUnit
    (hclass : gamma G 5 = ⊥) (p : WeakPair C.t) :
    descendedPsi C D hclass
        (descendedPhi C D hclass
          ((relationSubmodule C D).mkQ
            (CoordinateModule.yyUnit C D p))) =
      (relationSubmodule C D).mkQ
        (CoordinateModule.yyUnit C D p) := by
  simpa [expectedWord_yy C D p.i p.j p.2, relationClass] using
    descendedPsi_descendedPhi_expectedWord C D hclass
      [.y p.i, .y p.j]
      (by
        have hij : (BasicLetter.y p.i : CollectionLetter C D) ≤ .y p.j := by
          change (BasicLetter.finEquiv C.s C.t C.r D.q (.y p.i)).val ≤
            (BasicLetter.finEquiv C.s C.t C.r D.q (.y p.j)).val
          simpa using p.2
        simpa [OrderedWord] using hij)
      (by simp [Certificate.weight, collectionLetterWeight])

@[simp]
theorem descendedPsi_descendedPhi_centralGenerator
    (hclass : gamma G 5 = ⊥) (m : Fin D.q) :
    descendedPsi C D hclass
        (descendedPhi C D hclass
          ((relationSubmodule C D).mkQ
            (CoordinateModule.centralElement C D (D.generator m)))) =
      (relationSubmodule C D).mkQ
        (CoordinateModule.centralElement C D (D.generator m)) := by
  simpa [expectedWord_central, relationClass] using
    descendedPsi_descendedPhi_expectedWord C D hclass
      [.central m] (by simp [OrderedWord])
      (by simp [Certificate.weight, collectionLetterWeight])

@[simp] theorem cubicProjection_apply (e : CoordinateModule C D) :
    cubicProjection C D e = CoordinateModule.cubic C D e := rfl
@[simp] theorem mixedProjection_apply (e : CoordinateModule C D) :
    mixedProjection C D e = CoordinateModule.mixed C D e := rfl
@[simp] theorem freeZProjection_apply (e : CoordinateModule C D) :
    freeZProjection C D e = CoordinateModule.freeZ C D e := rfl
@[simp] theorem quarticProjection_apply (e : CoordinateModule C D) :
    quarticProjection C D e = CoordinateModule.quartic C D e := rfl
@[simp] theorem xxyProjection_apply (e : CoordinateModule C D) :
    xxyProjection C D e = CoordinateModule.xxy C D e := rfl
@[simp] theorem xzProjection_apply (e : CoordinateModule C D) :
    xzProjection C D e = CoordinateModule.xz C D e := rfl
@[simp] theorem yyProjection_apply (e : CoordinateModule C D) :
    yyProjection C D e = CoordinateModule.yy C D e := rfl
@[simp] theorem centralProjection_apply (e : CoordinateModule C D) :
    centralProjection C D e = CoordinateModule.central C D e := rfl

set_option maxHeartbeats 800000 in
/-- Every coordinate vector is the finite sum of its eight families of
coordinate units.  Cyclic coordinates are represented by their canonical
integer values. -/
theorem coordinateModule_eq_sum_units (e : CoordinateModule C D) :
    e =
      (∑ q, CoordinateModule.cubic C D e q •
        CoordinateModule.cubicUnit C D q) +
      (∑ i, ∑ k, CoordinateModule.mixed C D e i k •
        CoordinateModule.mixedUnit C D i k) +
      (∑ l, CoordinateModule.freeZ C D e l •
        CoordinateModule.freeZUnit C D l) +
      (∑ q, ((CoordinateModule.quartic C D e q).val : ℤ) •
        CoordinateModule.quarticUnit C D q) +
      (∑ p, ∑ k, ((CoordinateModule.xxy C D e p k).val : ℤ) •
        CoordinateModule.xxyUnit C D p k) +
      (∑ i, ∑ l, ((CoordinateModule.xz C D e i l).val : ℤ) •
        CoordinateModule.xzUnit C D i l) +
      (∑ p, ((CoordinateModule.yy C D e p).val : ℤ) •
        CoordinateModule.yyUnit C D p) +
      (∑ m, ((CoordinateModule.central C D e m).val : ℤ) •
        CoordinateModule.centralElement C D (D.generator m)) := by
  classical
  apply CoordinateModule.ext
  · funext q
    simp only [← cubicProjection_apply]
    simp only [map_add, map_sum, map_zsmul]
    simp [CoordinateModule.cubic, CoordinateModule.mixed,
      CoordinateModule.freeZ, CoordinateModule.quartic, CoordinateModule.xxy,
      CoordinateModule.xz, CoordinateModule.yy, CoordinateModule.central,
      CoordinateModule.cubicUnit, CoordinateModule.mixedUnit,
      CoordinateModule.freeZUnit, CoordinateModule.quarticUnit,
      CoordinateModule.xxyUnit, CoordinateModule.xzUnit,
      CoordinateModule.yyUnit, CoordinateModule.centralElement,
      CoordinateModule.mk]
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'
      simp [Pi.single_eq_of_ne (Ne.symm hq')]
    · simp
  · funext i k
    simp only [← mixedProjection_apply]
    simp only [map_add, map_sum, map_zsmul]
    simp [CoordinateModule.cubic, CoordinateModule.mixed,
      CoordinateModule.freeZ, CoordinateModule.quartic, CoordinateModule.xxy,
      CoordinateModule.xz, CoordinateModule.yy, CoordinateModule.central,
      CoordinateModule.cubicUnit, CoordinateModule.mixedUnit,
      CoordinateModule.freeZUnit, CoordinateModule.quarticUnit,
      CoordinateModule.xxyUnit, CoordinateModule.xzUnit,
      CoordinateModule.yyUnit, CoordinateModule.centralElement,
      CoordinateModule.mk]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [Pi.single_eq_of_ne (Ne.symm hk')]
      · simp
    · intro i' _ hi'
      simp [Pi.single_eq_of_ne (Ne.symm hi')]
    · simp
  · funext l
    simp only [← freeZProjection_apply]
    simp only [map_add, map_sum, map_zsmul]
    simp [CoordinateModule.cubic, CoordinateModule.mixed,
      CoordinateModule.freeZ, CoordinateModule.quartic, CoordinateModule.xxy,
      CoordinateModule.xz, CoordinateModule.yy, CoordinateModule.central,
      CoordinateModule.cubicUnit, CoordinateModule.mixedUnit,
      CoordinateModule.freeZUnit, CoordinateModule.quarticUnit,
      CoordinateModule.xxyUnit, CoordinateModule.xzUnit,
      CoordinateModule.yyUnit, CoordinateModule.centralElement,
      CoordinateModule.mk]
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      simp [Pi.single_eq_of_ne (Ne.symm hl')]
    · simp
  · funext q
    letI : NeZero (C.d q.i) := ⟨by have := C.d_ge_two q.i; omega⟩
    simp only [← quarticProjection_apply]
    simp only [map_add, map_sum, map_zsmul]
    simp [CoordinateModule.cubic, CoordinateModule.mixed,
      CoordinateModule.freeZ, CoordinateModule.quartic, CoordinateModule.xxy,
      CoordinateModule.xz, CoordinateModule.yy, CoordinateModule.central,
      CoordinateModule.cubicUnit, CoordinateModule.mixedUnit,
      CoordinateModule.freeZUnit, CoordinateModule.quarticUnit,
      CoordinateModule.xxyUnit, CoordinateModule.xzUnit,
      CoordinateModule.yyUnit, CoordinateModule.centralElement,
      CoordinateModule.mk, ]
    rw [Finset.sum_eq_single q]
    · simpa using (ZMod.natCast_zmod_val (CoordinateModule.quartic C D e q)).symm
    · intro q' _ hq'
      simp [Pi.single_eq_of_ne (Ne.symm hq')]
    · simp
  · funext p k
    letI : NeZero (Nat.gcd (C.d p.i) (C.e k)) :=
      ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by
        have := C.d_ge_two p.i
        omega))⟩
    simp only [← xxyProjection_apply]
    simp only [map_add, map_sum, map_zsmul]
    simp [CoordinateModule.cubic, CoordinateModule.mixed,
      CoordinateModule.freeZ, CoordinateModule.quartic, CoordinateModule.xxy,
      CoordinateModule.xz, CoordinateModule.yy, CoordinateModule.central,
      CoordinateModule.cubicUnit, CoordinateModule.mixedUnit,
      CoordinateModule.freeZUnit, CoordinateModule.quarticUnit,
      CoordinateModule.xxyUnit, CoordinateModule.xzUnit,
      CoordinateModule.yyUnit, CoordinateModule.centralElement,
      CoordinateModule.mk, ]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single k]
      · simpa using (ZMod.natCast_zmod_val (CoordinateModule.xxy C D e p k)).symm
      · intro k' _ hk'
        simp [Pi.single_eq_of_ne (Ne.symm hk')]
      · simp
    · intro p' _ hp'
      simp [Pi.single_eq_of_ne (Ne.symm hp')]
    · simp
  · funext i l
    letI : NeZero (Nat.gcd (C.d i) (C.f l)) :=
      ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by
        have := C.d_ge_two i
        omega))⟩
    simp only [← xzProjection_apply]
    simp only [map_add, map_sum, map_zsmul]
    simp [CoordinateModule.cubic, CoordinateModule.mixed,
      CoordinateModule.freeZ, CoordinateModule.quartic, CoordinateModule.xxy,
      CoordinateModule.xz, CoordinateModule.yy, CoordinateModule.central,
      CoordinateModule.cubicUnit, CoordinateModule.mixedUnit,
      CoordinateModule.freeZUnit, CoordinateModule.quarticUnit,
      CoordinateModule.xxyUnit, CoordinateModule.xzUnit,
      CoordinateModule.yyUnit, CoordinateModule.centralElement,
      CoordinateModule.mk, ]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simpa using (ZMod.natCast_zmod_val (CoordinateModule.xz C D e i l)).symm
      · intro l' _ hl'
        simp [Pi.single_eq_of_ne (Ne.symm hl')]
      · simp
    · intro i' _ hi'
      simp [Pi.single_eq_of_ne (Ne.symm hi')]
    · simp
  · funext p
    letI : NeZero (C.e p.i) := ⟨by have := C.e_ge_two p.i; omega⟩
    simp only [← yyProjection_apply]
    simp only [map_add, map_sum, map_zsmul]
    simp [CoordinateModule.cubic, CoordinateModule.mixed,
      CoordinateModule.freeZ, CoordinateModule.quartic, CoordinateModule.xxy,
      CoordinateModule.xz, CoordinateModule.yy, CoordinateModule.central,
      CoordinateModule.cubicUnit, CoordinateModule.mixedUnit,
      CoordinateModule.freeZUnit, CoordinateModule.quarticUnit,
      CoordinateModule.xxyUnit, CoordinateModule.xzUnit,
      CoordinateModule.yyUnit, CoordinateModule.centralElement,
      CoordinateModule.mk, ]
    rw [Finset.sum_eq_single p]
    · simpa using (ZMod.natCast_zmod_val (CoordinateModule.yy C D e p)).symm
    · intro p' _ hp'
      simp [Pi.single_eq_of_ne (Ne.symm hp')]
    · simp
  · funext m
    letI : NeZero (D.modulus m) := ⟨by have := D.modulus_gt_one m; omega⟩
    simp only [← centralProjection_apply]
    simp only [map_add, map_sum, map_zsmul]
    simp [CoordinateModule.cubic, CoordinateModule.mixed,
      CoordinateModule.freeZ, CoordinateModule.quartic, CoordinateModule.xxy,
      CoordinateModule.xz, CoordinateModule.yy, CoordinateModule.central,
      CoordinateModule.cubicUnit, CoordinateModule.mixedUnit,
      CoordinateModule.freeZUnit, CoordinateModule.quarticUnit,
      CoordinateModule.xxyUnit, CoordinateModule.xzUnit,
      CoordinateModule.yyUnit, CoordinateModule.centralElement,
      CoordinateModule.centralCoordinatesOf, CoordinateModule.mk,
      GammaFourCoordinates.generator, ]
    rw [Finset.sum_eq_single m]
    · simpa [Pi.mulSingle_apply] using
        (ZMod.natCast_zmod_val (CoordinateModule.central C D e m)).symm
    · intro m' _ hm'
      simp [hm']
    · simp

set_option maxHeartbeats 800000 in
/-- H21.  The descended `psi` is a left inverse of the descended coordinate
map on the presentation quotient. -/
theorem descendedPsi_comp_descendedPhi (hclass : gamma G 5 = ⊥) :
    (descendedPsi C D hclass).comp (descendedPhi C D hclass) =
      LinearMap.id := by
  apply LinearMap.ext
  intro ebar
  refine Quotient.inductionOn ebar ?_
  intro e
  change descendedPsi C D hclass
      (descendedPhi C D hclass ((relationSubmodule C D).mkQ e)) =
    (relationSubmodule C D).mkQ e
  rw [descendedPhi_mkQ]
  change descendedPsi C D hclass (Phi C D e) = relationClass C D e
  rw [coordinateModule_eq_sum_units C D e]
  simp only [map_add, map_sum, map_zsmul, relationClass]
  simp_rw [← descendedPhi_mkQ C D hclass]
  simp only [
    descendedPsi_descendedPhi_cubicUnit,
    descendedPsi_descendedPhi_mixedUnit,
    descendedPsi_descendedPhi_freeZUnit,
    descendedPsi_descendedPhi_quarticUnit,
    descendedPsi_descendedPhi_xxyUnit,
    descendedPsi_descendedPhi_xzUnit,
    descendedPsi_descendedPhi_yyUnit,
    descendedPsi_descendedPhi_centralGenerator]

/-- H22.  The descended coordinate map is also a left inverse of the
descended `psi`.  The proof is checked on the four families of the integral
basis of `I³` and then descends through `I³/I⁵`. -/
theorem descendedPhi_comp_descendedPsi (hclass : gamma G 5 = ⊥) :
    (descendedPhi C D hclass).comp (descendedPsi C D hclass) =
      LinearMap.id := by
  have hI3 :
      (descendedPhi C D hclass).comp (psi C D hclass) =
        (I5InI3 G).mkQ := by
    apply (i3Basis C D hclass).ext
    intro u
    rcases u with i | k | p | a
    · change descendedPhi C D hclass
          (psi C D hclass
            (i3Basis C D hclass (Sum.inl i))) =
        (I5InI3 G).mkQ (i3Basis C D hclass (Sum.inl i))
      rw [psi_i3Basis]
      change descendedPhi C D hclass
          (expectedWord C D (List.replicate (C.d i.1) (.x i.1))) = _
      have hordered : OrderedWord
          (List.replicate (C.d i.1) (.x i.1) :
            List (CollectionLetter C D)) := by
        simp [OrderedWord]
      have hweight : 3 ≤ Certificate.weight
          (collectionLetterWeight C D)
          (List.replicate (C.d i.1) (.x i.1)) := by
        simpa [Certificate.weight, collectionLetterWeight] using i.2
      rw [descendedPhi_expectedWord C D hclass _ hordered hweight]
      apply congrArg ((I5InI3 G).mkQ)
      apply Subtype.ext
      rw [coe_orderedWordI3, coe_i3Basis]
      simp [i3GeneratorValue, Certificate.evalWord, collectionLetterValue]
    · change descendedPhi C D hclass
          (psi C D hclass
            (i3Basis C D hclass (Sum.inr (Sum.inl k)))) =
        (I5InI3 G).mkQ
          (i3Basis C D hclass (Sum.inr (Sum.inl k)))
      rw [psi_i3Basis]
      change descendedPhi C D hclass
          (expectedWord C D (List.replicate (C.e k) (.y k))) = _
      have hordered : OrderedWord
          (List.replicate (C.e k) (.y k) :
            List (CollectionLetter C D)) := by
        simp [OrderedWord]
      have hweight : 3 ≤ Certificate.weight
          (collectionLetterWeight C D)
          (List.replicate (C.e k) (.y k)) := by
        have hk := C.e_ge_two k
        simp [Certificate.weight, collectionLetterWeight]
        omega
      rw [descendedPhi_expectedWord C D hclass _ hordered hweight]
      apply congrArg ((I5InI3 G).mkQ)
      apply Subtype.ext
      rw [coe_orderedWordI3, coe_i3Basis]
      simp [i3GeneratorValue, Certificate.evalWord, collectionLetterValue]
    · change descendedPhi C D hclass
          (psi C D hclass
            (i3Basis C D hclass
              (Sum.inr (Sum.inr (Sum.inl p))))) =
        (I5InI3 G).mkQ
          (i3Basis C D hclass (Sum.inr (Sum.inr (Sum.inl p))))
      rw [psi_i3Basis]
      change descendedPhi C D hclass
          (relationClass C D
            (scaledQuadraticCoordinate C D
              (WeakPair.mk p.1.1 p.1.2 p.2))) = _
      rw [show relationClass C D
          (scaledQuadraticCoordinate C D
            (WeakPair.mk p.1.1 p.1.2 p.2)) =
          (relationSubmodule C D).mkQ
            (scaledQuadraticCoordinate C D
              (WeakPair.mk p.1.1 p.1.2 p.2)) from rfl,
        descendedPhi_mkQ,
        Phi_scaledQuadraticCoordinate C D hclass]
      apply congrArg ((I5InI3 G).mkQ)
      apply Subtype.ext
      rw [coe_i3Basis]
      rfl
    · change descendedPhi C D hclass
          (psi C D hclass
            (i3Basis C D hclass
              (Sum.inr (Sum.inr (Sum.inr a))))) =
        (I5InI3 G).mkQ
          (i3Basis C D hclass (Sum.inr (Sum.inr (Sum.inr a))))
      rw [psi_i3Basis]
      change descendedPhi C D hclass
          (expectedWord C D (collectionWord C D a.1)) = _
      have hordered : OrderedWord (collectionWord C D a.1) :=
        collectionWord_ordered C D a.1
      have hweight : 3 ≤ Certificate.weight
          (collectionLetterWeight C D) (collectionWord C D a.1) := by
        rw [weight_collectionWord]
        exact a.2
      rw [descendedPhi_expectedWord C D hclass _ hordered hweight]
      apply congrArg ((I5InI3 G).mkQ)
      apply Subtype.ext
      rw [coe_orderedWordI3, coe_i3Basis]
      exact evalWord_collectionWord C D a.1
  apply LinearMap.ext
  intro q
  refine Quotient.inductionOn q ?_
  intro z
  change descendedPhi C D hclass
      (descendedPsi C D hclass ((I5InI3 G).mkQ z)) =
    (I5InI3 G).mkQ z
  rw [descendedPsi_mkQ]
  exact LinearMap.congr_fun hI3 z

/-- H23.  Tahara's eight coordinate families modulo the seven displayed
relation families give exactly the augmentation quotient `I³/I⁵`. -/
noncomputable def presentationEquiv (hclass : gamma G 5 = ⊥) :
    PresentationQuotient C D ≃ₗ[ℤ] AugQuotient35 G :=
  LinearEquiv.ofLinear (descendedPhi C D hclass)
    (descendedPsi C D hclass)
    (descendedPhi_comp_descendedPsi C D hclass)
    (descendedPsi_comp_descendedPhi C D hclass)

@[simp]
theorem presentationEquiv_apply (hclass : gamma G 5 = ⊥)
    (e : PresentationQuotient C D) :
    presentationEquiv C D hclass e = descendedPhi C D hclass e :=
  rfl

/-- The seven explicit relation families generate the whole kernel of the
coordinate map, rather than merely a submodule of it. -/
theorem ker_Phi_eq_relationSubmodule (hclass : gamma G 5 = ⊥) :
    LinearMap.ker (Phi C D) = relationSubmodule C D := by
  apply le_antisymm
  · intro e he
    have hphi : Phi C D e = 0 := LinearMap.mem_ker.mp he
    have hclassZero : (relationSubmodule C D).mkQ e = 0 := by
      calc
        (relationSubmodule C D).mkQ e =
            descendedPsi C D hclass
              (descendedPhi C D hclass
                ((relationSubmodule C D).mkQ e)) :=
          (LinearMap.congr_fun
            (descendedPsi_comp_descendedPhi C D hclass)
            ((relationSubmodule C D).mkQ e)).symm
        _ = descendedPsi C D hclass (Phi C D e) := by
          rw [descendedPhi_mkQ]
        _ = 0 := by rw [hphi, map_zero]
    exact (Submodule.Quotient.mk_eq_zero (relationSubmodule C D)).mp hclassZero
  · exact relationSubmodule_le_ker_Phi C D hclass

end CyclicCoordinates

end Tahara
