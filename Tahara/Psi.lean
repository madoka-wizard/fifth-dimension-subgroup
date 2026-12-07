import Tahara.RelationSoundness

/-!
# The basis-defined candidate inverse

This file starts the H-series construction.  The map `psi` is defined on the
actual integral basis of `I³`; no quotient presentation or injectivity claim
is assumed.  Its values are the literal coordinates prescribed in (14.1).
-/

namespace Tahara

variable {G : Type*} [Group G]

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

/-- The quotient of the coordinate module by the seven explicit relation
families. -/
abbrev PresentationQuotient :=
  CoordinateModule C D ⧸ relationSubmodule C D

/-- Class of a coordinate vector in the presented module. -/
noncomputable def relationClass (e : CoordinateModule C D) :
    PresentationQuotient C D :=
  (relationSubmodule C D).mkQ e

/-- The coordinate attached to an ordered monomial of weight three or four.
Every other list is assigned zero.  The order checks make this a total
function; all uses on collected words discharge them from orderedness. -/
noncomputable def wordCoordinate :
    List (CollectionLetter C D) → CoordinateModule C D
  | [.x i, .x j, .x k] =>
      if hij : i ≤ j then
        if hjk : j ≤ k then
          CoordinateModule.cubicUnit C D
            (WeakTriple.mk i j k hij hjk)
        else 0
      else 0
  | [.x i, .y k] => CoordinateModule.mixedUnit C D i k
  | [.z l] => CoordinateModule.freeZUnit C D l
  | [.x i, .x j, .x k, .x l] =>
      if hij : i ≤ j then
        if hjk : j ≤ k then
          if hkl : k ≤ l then
            CoordinateModule.quarticUnit C D
              (WeakQuadruple.mk i j k l hij hjk hkl)
          else 0
        else 0
      else 0
  | [.x i, .x j, .y k] =>
      if hij : i ≤ j then
        CoordinateModule.xxyUnit C D (WeakPair.mk i j hij) k
      else 0
  | [.x i, .z l] => CoordinateModule.xzUnit C D i l
  | [.y k, .y l] =>
      if hkl : k ≤ l then
        CoordinateModule.yyUnit C D (WeakPair.mk k l hkl)
      else 0
  | [.central m] =>
      CoordinateModule.centralElement C D (D.generator m)
  | _ => 0

/-- Expected value of a collected word in `E/R`.  Since the only recognized
patterns have weight three or four, this is automatically zero in weight at
least five. -/
noncomputable def expectedWord
    (word : List (CollectionLetter C D)) : PresentationQuotient C D :=
  relationClass C D (wordCoordinate C D word)

/-- The values prescribed on the four families of the integral `I³` basis. -/
noncomputable def psiBasisValue :
    I3GeneratorIndex C D → PresentationQuotient C D
  | Sum.inl i =>
      expectedWord C D (List.replicate (C.d i.1) (.x i.1))
  | Sum.inr (Sum.inl k) =>
      expectedWord C D (List.replicate (C.e k) (.y k))
  | Sum.inr (Sum.inr (Sum.inl p)) =>
      relationClass C D
        (scaledQuadraticCoordinate C D
          (WeakPair.mk p.1.1 p.1.2 p.2))
  | Sum.inr (Sum.inr (Sum.inr a)) =>
      expectedWord C D (collectionWord C D a.1)

/-- H1, definition: the candidate inverse on `I³`, constructed from its
proved integral basis. -/
noncomputable def psi (hclass : gamma G 5 = ⊥) :
    AugPow G 3 →ₗ[ℤ] PresentationQuotient C D :=
  (i3Basis C D hclass).constr ℤ (psiBasisValue C D)

@[simp]
theorem psi_i3Basis (hclass : gamma G 5 = ⊥)
    (u : I3GeneratorIndex C D) :
    psi C D hclass (i3Basis C D hclass u) =
      psiBasisValue C D u := by
  exact Module.Basis.constr_basis (i3Basis C D hclass) ℤ
    (psiBasisValue C D) u

@[simp]
theorem expectedWord_cubic (i j k : Fin C.s)
    (hij : i ≤ j) (hjk : j ≤ k) :
    expectedWord C D [.x i, .x j, .x k] =
      relationClass C D
        (CoordinateModule.cubicUnit C D
          (WeakTriple.mk i j k hij hjk)) := by
  simp [expectedWord, wordCoordinate, hij, hjk]

@[simp]
theorem expectedWord_mixed (i : Fin C.s) (k : Fin C.t) :
    expectedWord C D [.x i, .y k] =
      relationClass C D (CoordinateModule.mixedUnit C D i k) := by
  rfl

@[simp]
theorem expectedWord_freeZ (l : Fin C.r) :
    expectedWord C D [.z l] =
      relationClass C D (CoordinateModule.freeZUnit C D l) := by
  rfl

@[simp]
theorem expectedWord_quartic (i j k l : Fin C.s)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    expectedWord C D [.x i, .x j, .x k, .x l] =
      relationClass C D
        (CoordinateModule.quarticUnit C D
          (WeakQuadruple.mk i j k l hij hjk hkl)) := by
  simp [expectedWord, wordCoordinate, hij, hjk, hkl]

@[simp]
theorem expectedWord_xxy (i j : Fin C.s) (k : Fin C.t)
    (hij : i ≤ j) :
    expectedWord C D [.x i, .x j, .y k] =
      relationClass C D
        (CoordinateModule.xxyUnit C D (WeakPair.mk i j hij) k) := by
  simp [expectedWord, wordCoordinate, hij]

@[simp]
theorem expectedWord_xz (i : Fin C.s) (l : Fin C.r) :
    expectedWord C D [.x i, .z l] =
      relationClass C D (CoordinateModule.xzUnit C D i l) := by
  rfl

@[simp]
theorem expectedWord_yy (k l : Fin C.t) (hkl : k ≤ l) :
    expectedWord C D [.y k, .y l] =
      relationClass C D
        (CoordinateModule.yyUnit C D (WeakPair.mk k l hkl)) := by
  simp [expectedWord, wordCoordinate, hkl]

@[simp]
theorem expectedWord_central (m : Fin D.q) :
    expectedWord C D [.central m] =
      relationClass C D
        (CoordinateModule.centralElement C D (D.generator m)) := by
  rfl

theorem relationClass_zsmul_eq_zero {n : ℕ} {e : CoordinateModule C D}
    (h : (n : ℤ) • e = 0) :
    (n : ℤ) • relationClass C D e = 0 := by
  rw [relationClass, ← map_zsmul, h, map_zero]

theorem modulus_smul_expectedWord_quartic
    (i j k l : Fin C.s) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (selected : CollectionLetter C D)
    (hmem : selected ∈ [.x i, .x j, .x k, .x l]) :
    (collectionLetterModulus C D selected : ℤ) •
      expectedWord C D [.x i, .x j, .x k, .x l] = 0 := by
  rw [expectedWord_quartic C D i j k l hij hjk hkl]
  simp at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.quarticUnit_annihilated_of_dvd C D
      (WeakQuadruple.mk i j k l hij hjk hkl) (C.d i) (dvd_refl _)
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.quarticUnit_annihilated_of_dvd C D
      (WeakQuadruple.mk i j k l hij hjk hkl) (C.d j)
      (C.d_dvd_of_le hij)
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.quarticUnit_annihilated_of_dvd C D
      (WeakQuadruple.mk i j k l hij hjk hkl) (C.d k)
      (C.d_dvd_of_le (hij.trans hjk))
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.quarticUnit_annihilated_of_dvd C D
      (WeakQuadruple.mk i j k l hij hjk hkl) (C.d l)
      (C.d_dvd_of_le (hij.trans (hjk.trans hkl)))

theorem modulus_smul_expectedWord_xxy
    (i j : Fin C.s) (k : Fin C.t) (hij : i ≤ j)
    (selected : CollectionLetter C D)
    (hmem : selected ∈ [.x i, .x j, .y k]) :
    (collectionLetterModulus C D selected : ℤ) •
      expectedWord C D [.x i, .x j, .y k] = 0 := by
  rw [expectedWord_xxy C D i j k hij]
  simp at hmem
  rcases hmem with rfl | rfl | rfl
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.xxyUnit_annihilated_of_dvd C D
      (WeakPair.mk i j hij) k (C.d i)
      (Nat.gcd_dvd_left _ _)
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.xxyUnit_annihilated_of_dvd C D
      (WeakPair.mk i j hij) k (C.d j)
      ((Nat.gcd_dvd_left _ _).trans (C.d_dvd_of_le hij))
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.xxyUnit_annihilated_of_dvd C D
      (WeakPair.mk i j hij) k (C.e k)
      (Nat.gcd_dvd_right _ _)

theorem modulus_smul_expectedWord_xz
    (i : Fin C.s) (l : Fin C.r) (selected : CollectionLetter C D)
    (hmem : selected ∈ [.x i, .z l]) :
    (collectionLetterModulus C D selected : ℤ) •
      expectedWord C D [.x i, .z l] = 0 := by
  rw [expectedWord_xz C D i l]
  simp at hmem
  rcases hmem with rfl | rfl
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.xzUnit_annihilated_of_dvd C D _ _ _
      (Nat.gcd_dvd_left _ _)
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.xzUnit_annihilated_of_dvd C D _ _ _
      (Nat.gcd_dvd_right _ _)

theorem modulus_smul_expectedWord_yy
    (k l : Fin C.t) (hkl : k ≤ l) (selected : CollectionLetter C D)
    (hmem : selected ∈ [.y k, .y l]) :
    (collectionLetterModulus C D selected : ℤ) •
      expectedWord C D [.y k, .y l] = 0 := by
  rw [expectedWord_yy C D k l hkl]
  simp at hmem
  rcases hmem with rfl | rfl
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.yyUnit_annihilated_of_dvd C D
      (WeakPair.mk k l hkl) (C.e k) (dvd_refl _)
  · apply relationClass_zsmul_eq_zero C D
    exact CoordinateModule.yyUnit_annihilated_of_dvd C D
      (WeakPair.mk k l hkl) (C.e l)
      (C.e_dvd_of_le hkl)

theorem modulus_smul_expectedWord_central (m : Fin D.q) :
    (collectionLetterModulus C D (.central m) : ℤ) •
      expectedWord C D [.central m] = 0 := by
  apply relationClass_zsmul_eq_zero C D
  exact CoordinateModule.centralGeneratorElement_annihilated C D m

/-- H6, in a form independent of the surrounding power reduction: the
modulus of any selected letter in an ordered weight-four word annihilates
the word's coordinate. -/
theorem modulus_smul_expectedWord_of_ordered_weight_four
    (word : List (CollectionLetter C D)) (hordered : OrderedWord word)
    (hweight : Certificate.weight (collectionLetterWeight C D) word = 4)
    (selected : CollectionLetter C D) (hmem : selected ∈ word) :
    (collectionLetterModulus C D selected : ℤ) •
      expectedWord C D word = 0 := by
  cases word with
  | nil => simp at hmem
  | cons a tail =>
      cases tail with
      | nil =>
          cases a with
          | x i => simp [Certificate.weight, collectionLetterWeight] at hweight
          | y k => simp [Certificate.weight, collectionLetterWeight] at hweight
          | z l => simp [Certificate.weight, collectionLetterWeight] at hweight
          | central m =>
              have hs : selected = .central m := by simpa using hmem
              subst selected
              exact modulus_smul_expectedWord_central C D m
      | cons b tail =>
          cases tail with
          | nil =>
              cases a with
              | x i =>
                  cases b with
                  | x j =>
                      simp [Certificate.weight, collectionLetterWeight] at hweight
                  | y k =>
                      simp [Certificate.weight, collectionLetterWeight] at hweight
                  | z l =>
                      exact modulus_smul_expectedWord_xz C D i l selected hmem
                  | central m =>
                      simp [Certificate.weight, collectionLetterWeight] at hweight
              | y k =>
                  cases b with
                  | x i =>
                      simp [Certificate.weight, collectionLetterWeight] at hweight
                  | y l =>
                      have hkl : k ≤ l := by
                        have hab : (.y k : CollectionLetter C D) ≤ .y l := by
                          simpa [OrderedWord] using hordered
                        change C.s + k.val ≤ C.s + l.val at hab
                        omega
                      exact modulus_smul_expectedWord_yy C D k l hkl selected hmem
                  | z l =>
                      simp [Certificate.weight, collectionLetterWeight] at hweight
                  | central m =>
                      simp [Certificate.weight, collectionLetterWeight] at hweight
              | z l =>
                  cases b with
                  | x i =>
                      have hab : (.z l : CollectionLetter C D) ≤ .x i := by
                        simpa [OrderedWord] using hordered
                      exact (not_le_of_gt (collectionLetter_lt_of_weight_lt C D
                        (by simp [collectionLetterWeight] :
                          collectionLetterWeight C D (.x i) <
                            collectionLetterWeight C D (.z l)))) hab |>.elim
                  | y k =>
                      simp [Certificate.weight, collectionLetterWeight] at hweight
                  | z l' =>
                      simp [Certificate.weight, collectionLetterWeight] at hweight
                  | central m =>
                      simp [Certificate.weight, collectionLetterWeight] at hweight
              | central m =>
                  cases b <;>
                    simp [Certificate.weight, collectionLetterWeight] at hweight
          | cons c tail =>
              cases tail with
              | nil =>
                  cases a with
                  | x i =>
                      cases b with
                      | x j =>
                          cases c with
                          | x k =>
                              simp [Certificate.weight,
                                collectionLetterWeight] at hweight
                          | y k =>
                              have hij : i ≤ j := by
                                have hs := hordered
                                simp [OrderedWord] at hs
                                have hab : (.x i : CollectionLetter C D) ≤ .x j :=
                                  hs.1.1
                                change i.val ≤ j.val
                                exact hab
                              exact modulus_smul_expectedWord_xxy C D i j k hij
                                selected hmem
                          | z l =>
                              simp [Certificate.weight,
                                collectionLetterWeight] at hweight
                          | central m =>
                              simp [Certificate.weight,
                                collectionLetterWeight] at hweight
                      | y k =>
                          cases c with
                          | x j =>
                              have hs := hordered
                              simp [OrderedWord] at hs
                              have hyx : (.y k : CollectionLetter C D) ≤ .x j :=
                                hs.2
                              exact (not_le_of_gt (collectionLetter_lt_of_weight_lt C D
                                (by simp [collectionLetterWeight] :
                                  collectionLetterWeight C D (.x j) <
                                    collectionLetterWeight C D (.y k)))) hyx |>.elim
                          | y l =>
                              simp [Certificate.weight,
                                collectionLetterWeight] at hweight
                          | z l =>
                              simp [Certificate.weight,
                                collectionLetterWeight] at hweight
                          | central m =>
                              simp [Certificate.weight,
                                collectionLetterWeight] at hweight
                      | z l =>
                          cases c <;>
                            simp [Certificate.weight,
                              collectionLetterWeight] at hweight
                      | central m =>
                          cases c <;>
                            simp [Certificate.weight,
                              collectionLetterWeight] at hweight
                  | y k =>
                      cases b with
                      | x i =>
                          cases c with
                          | x j =>
                              have hs := hordered
                              simp [OrderedWord] at hs
                              have hyx : (.y k : CollectionLetter C D) ≤ .x i :=
                                hs.1.1
                              exact (not_le_of_gt (collectionLetter_lt_of_weight_lt C D
                                (by simp [collectionLetterWeight] :
                                  collectionLetterWeight C D (.x i) <
                                    collectionLetterWeight C D (.y k)))) hyx |>.elim
                          | y l =>
                              simp [Certificate.weight,
                                collectionLetterWeight] at hweight
                          | z l =>
                              simp [Certificate.weight,
                                collectionLetterWeight] at hweight
                          | central m =>
                              simp [Certificate.weight,
                                collectionLetterWeight] at hweight
                      | y l =>
                          cases c <;>
                            simp [Certificate.weight,
                              collectionLetterWeight] at hweight
                      | z l =>
                          cases c <;>
                            simp [Certificate.weight,
                              collectionLetterWeight] at hweight
                      | central m =>
                          cases c <;>
                            simp [Certificate.weight,
                              collectionLetterWeight] at hweight
                  | z l =>
                      cases b <;> cases c <;>
                        simp [Certificate.weight,
                          collectionLetterWeight] at hweight
                  | central m =>
                      cases b <;> cases c <;>
                        simp [Certificate.weight,
                          collectionLetterWeight] at hweight
              | cons d tail =>
                  cases tail with
                  | nil =>
                      cases a with
                      | x i =>
                          cases b with
                          | x j =>
                              cases c with
                              | x k =>
                                  cases d with
                                  | x l =>
                                      have hij : i ≤ j := by
                                        have hs := hordered
                                        simp [OrderedWord] at hs
                                        have hab : (.x i : CollectionLetter C D) ≤
                                            .x j := hs.1.1
                                        change i.val ≤ j.val
                                        exact hab
                                      have hjk : j ≤ k := by
                                        have hs := hordered
                                        simp [OrderedWord] at hs
                                        have hab : (.x j : CollectionLetter C D) ≤
                                            .x k := hs.2.1.1
                                        change j.val ≤ k.val
                                        exact hab
                                      have hkl : k ≤ l := by
                                        have hs := hordered
                                        simp [OrderedWord] at hs
                                        have hab : (.x k : CollectionLetter C D) ≤
                                            .x l := hs.2.2
                                        change k.val ≤ l.val
                                        exact hab
                                      exact modulus_smul_expectedWord_quartic C D
                                        i j k l hij hjk hkl selected hmem
                                  | y k =>
                                      simp [Certificate.weight,
                                        collectionLetterWeight] at hweight
                                  | z l =>
                                      simp [Certificate.weight,
                                        collectionLetterWeight] at hweight
                                  | central m =>
                                      simp [Certificate.weight,
                                        collectionLetterWeight] at hweight
                              | y k =>
                                  cases d <;>
                                    simp [Certificate.weight,
                                      collectionLetterWeight] at hweight
                              | z l =>
                                  cases d <;>
                                    simp [Certificate.weight,
                                      collectionLetterWeight] at hweight
                              | central m =>
                                  cases d <;>
                                    simp [Certificate.weight,
                                      collectionLetterWeight] at hweight
                          | y k =>
                              cases c <;> cases d <;>
                                simp [Certificate.weight,
                                  collectionLetterWeight] at hweight
                          | z l =>
                              cases c <;> cases d <;>
                                simp [Certificate.weight,
                                  collectionLetterWeight] at hweight
                          | central m =>
                              cases c <;> cases d <;>
                                simp [Certificate.weight,
                                  collectionLetterWeight] at hweight
                      | y k =>
                          cases b <;> cases c <;> cases d <;>
                            simp [Certificate.weight,
                              collectionLetterWeight] at hweight
                      | z l =>
                          cases b <;> cases c <;> cases d <;>
                            simp [Certificate.weight,
                              collectionLetterWeight] at hweight
                      | central m =>
                          cases b <;> cases c <;> cases d <;>
                            simp [Certificate.weight,
                              collectionLetterWeight] at hweight
                  | cons e tail =>
                      rw [expectedWord]
                      have hz : wordCoordinate C D (a :: b :: c :: d :: e :: tail) = 0 := by
                        cases a <;> cases b <;> cases c <;> cases d <;>
                          cases e <;> rfl
                      rw [hz]
                      simp [relationClass]

/-- A recognized coordinate word has weight at most four. -/
theorem wordCoordinate_eq_zero_of_weight_ge_five
    (word : List (CollectionLetter C D))
    (hweight : 5 ≤ Certificate.weight (collectionLetterWeight C D) word) :
    wordCoordinate C D word = 0 := by
  cases word with
  | nil => simp [Certificate.weight] at hweight
  | cons a tail =>
      cases tail with
      | nil =>
          cases a <;>
            simp [Certificate.weight,
              collectionLetterWeight] at hweight ⊢
      | cons b tail =>
          cases tail with
          | nil =>
              cases a <;> cases b <;>
                simp [wordCoordinate, Certificate.weight,
                  collectionLetterWeight] at hweight ⊢
          | cons c tail =>
              cases tail with
              | nil =>
                  cases a <;> cases b <;> cases c <;>
                    simp [wordCoordinate, Certificate.weight,
                      collectionLetterWeight] at hweight ⊢
              | cons d tail =>
                  cases tail with
                  | nil =>
                      cases a <;> cases b <;> cases c <;> cases d <;>
                        simp [wordCoordinate, Certificate.weight,
                          collectionLetterWeight] at hweight ⊢
                  | cons e tail =>
                      cases a <;> cases b <;> cases c <;> cases d <;>
                        cases e <;> rfl

theorem expectedWord_eq_zero_of_weight_ge_five
    (word : List (CollectionLetter C D))
    (hweight : 5 ≤ Certificate.weight (collectionLetterWeight C D) word) :
    expectedWord C D word = 0 := by
  rw [expectedWord, wordCoordinate_eq_zero_of_weight_ge_five C D word hweight]
  exact map_zero (relationSubmodule C D).mkQ

/-- An ordered word of assigned weight at least three, regarded as an actual
element of the domain of `psi`. -/
noncomputable def orderedWordI3
    (word : List (CollectionLetter C D))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D) word) :
    AugPow G 3 :=
  ⟨Certificate.evalWord
      (fun l => delta G (collectionLetterValue C D l)) word,
    AugPow_antitone_of_pos G (by omega) hweight
      (evalWord_mem_AugPow_weight C D word)⟩

@[simp]
theorem coe_orderedWordI3
    (word : List (CollectionLetter C D))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D) word) :
    ((orderedWordI3 C D word hweight : AugPow G 3) : ZG G) =
      Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) word :=
  rfl

/-- Evaluation of a certificate whose terms all have weight at least three,
as an element of `I³`. -/
noncomputable def certificateI3
    (cert : Certificate.Cert (CollectionLetter C D))
    (hweight : Certificate.MinWeight (collectionLetterWeight C D) 3 cert) :
    AugPow G 3 :=
  ⟨Certificate.eval
      (fun l => delta G (collectionLetterValue C D l)) cert,
    Certificate.eval_mem_submodule
      (fun l => delta G (collectionLetterValue C D l)) (AugPow G 3) cert
      (fun term hterm => Submodule.smul_mem _ _
        (AugPow_antitone_of_pos G (by omega) (hweight term hterm)
          (evalWord_mem_AugPow_weight C D term.2)))⟩

@[simp]
theorem coe_certificateI3
    (cert : Certificate.Cert (CollectionLetter C D))
    (hweight : Certificate.MinWeight (collectionLetterWeight C D) 3 cert) :
    ((certificateI3 C D cert hweight : AugPow G 3) : ZG G) =
      Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) cert :=
  rfl

/-! ## H1: the directly assigned cases -/

/-- A bounded ordered word of weight at least three is evaluated by `psi`
exactly as prescribed by its coordinate pattern.  This is the high basic
product family of the `I³` basis. -/
theorem psi_orderedWord_of_bounded (hclass : gamma G 5 = ⊥)
    (word : List (CollectionLetter C D)) (hordered : OrderedWord word)
    (hbounded : BoundedWord C D word)
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D) word) :
    psi C D hclass (orderedWordI3 C D word hweight) =
      expectedWord C D word := by
  let a := basicExponentOfBoundedWord C D word hbounded
  have haweight : 3 ≤ basicWeight C D a := by
    simpa only [a,
      basicWeight_basicExponentOfBoundedWord C D hordered hbounded] using hweight
  let u : I3GeneratorIndex C D :=
    Sum.inr (Sum.inr (Sum.inr ⟨a, haweight⟩))
  have harg : orderedWordI3 C D word hweight = i3Basis C D hclass u := by
    apply Subtype.ext
    rw [coe_orderedWordI3, coe_i3Basis]
    simp only [u, i3GeneratorValue]
    exact evalWord_eq_basicProduct_of_bounded C D hordered hbounded
  rw [harg, psi_i3Basis]
  change expectedWord C D (collectionWord C D a) = expectedWord C D word
  rw [collectionWord_basicExponentOfBoundedWord C D hordered hbounded]

/-- The retained full `X_i` power is evaluated by its defining basis value. -/
theorem psi_xFull (hclass : gamma G 5 = ⊥) (i : Fin C.s)
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      (List.replicate (C.d i) (.x i))) :
    psi C D hclass
        (orderedWordI3 C D (List.replicate (C.d i) (.x i)) hweight) =
      expectedWord C D (List.replicate (C.d i) (.x i)) := by
  have hi : 3 ≤ C.d i := by
    simpa [Certificate.weight, collectionLetterWeight] using hweight
  let u : I3GeneratorIndex C D := Sum.inl ⟨i, hi⟩
  have harg :
      orderedWordI3 C D (List.replicate (C.d i) (.x i)) hweight =
        i3Basis C D hclass u := by
    apply Subtype.ext
    rw [coe_orderedWordI3, coe_i3Basis]
    simp [u, i3GeneratorValue, Certificate.evalWord, collectionLetterValue]
  rw [harg, psi_i3Basis]
  rfl

/-- The retained full `Y_k` power is evaluated by its defining basis value. -/
theorem psi_yFull (hclass : gamma G 5 = ⊥) (k : Fin C.t)
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      (List.replicate (C.e k) (.y k))) :
    psi C D hclass
        (orderedWordI3 C D (List.replicate (C.e k) (.y k)) hweight) =
      expectedWord C D (List.replicate (C.e k) (.y k)) := by
  let u : I3GeneratorIndex C D := Sum.inr (Sum.inl k)
  have harg :
      orderedWordI3 C D (List.replicate (C.e k) (.y k)) hweight =
        i3Basis C D hclass u := by
    apply Subtype.ext
    rw [coe_orderedWordI3, coe_i3Basis]
    simp [u, i3GeneratorValue, Certificate.evalWord, collectionLetterValue]
  rw [harg, psi_i3Basis]
  rfl

/-- The grouped weight-two linear term is kept integral and is evaluated as
the scaled-quadratic basis vector; no division by `d_i` is performed. -/
theorem psi_scaledQuadratic (hclass : gamma G 5 = ⊥)
    (p : OrderedXPair C) :
    psi C D hclass (i3Basis C D hclass
      (Sum.inr (Sum.inr (Sum.inl p)))) =
      relationClass C D
        (scaledQuadraticCoordinate C D (WeakPair.mk p.1.1 p.1.2 p.2)) := by
  rw [psi_i3Basis]
  rfl

/-! ## H2: consuming strictly smaller high-weight certificates -/

/-- The strong induction hypothesis used in one exponent-reduction step.
Keeping it as an explicit argument prevents any circular use of the later
theorem that `psi` annihilates `I⁵`. -/
def PsiInductionHypothesis (hclass : gamma G 5 = ⊥)
    (exponent : CollectionLetter C D → ℕ) : Prop :=
  ∀ (word : List (CollectionLetter C D)), OrderedWord word →
    CollectionExponentLT C D (wordExponent C D word) exponent →
    ∀ hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D) word,
      psi C D hclass (orderedWordI3 C D word hweight) =
        expectedWord C D word

/-- Coordinate-side evaluation of a literal certificate. -/
noncomputable def expectedCertificate
    (cert : Certificate.Cert (CollectionLetter C D)) :
    PresentationQuotient C D :=
  (cert.map fun term => term.1 • expectedWord C D term.2).sum

@[simp]
theorem expectedCertificate_nil :
    expectedCertificate C D [] = 0 := by
  rfl

@[simp]
theorem expectedCertificate_cons
    (term : ℤ × List (CollectionLetter C D))
    (cert : Certificate.Cert (CollectionLetter C D)) :
    expectedCertificate C D (term :: cert) =
      term.1 • expectedWord C D term.2 + expectedCertificate C D cert := by
  rfl

@[simp]
theorem expectedCertificate_append
    (left right : Certificate.Cert (CollectionLetter C D)) :
    expectedCertificate C D (left ++ right) =
      expectedCertificate C D left + expectedCertificate C D right := by
  simp [expectedCertificate, List.map_append, List.sum_append]

@[simp]
theorem expectedCertificate_scale (z : ℤ)
    (cert : Certificate.Cert (CollectionLetter C D)) :
    expectedCertificate C D (Certificate.scale z cert) =
      z • expectedCertificate C D cert := by
  induction cert with
  | nil => simp [Certificate.scale]
  | cons term tail ih =>
      simp only [Certificate.scale, List.map_cons, expectedCertificate_cons]
      change (z * term.1) • expectedWord C D term.2 +
          expectedCertificate C D (Certificate.scale z tail) =
        z • (term.1 • expectedWord C D term.2 +
          expectedCertificate C D tail)
      rw [ih, zsmul_add, mul_zsmul]

theorem expectedCertificate_eq_zero_of_allWords
    (cert : Certificate.Cert (CollectionLetter C D))
    (hzero : Certificate.AllWords
      (fun word => expectedWord C D word = 0) cert) :
    expectedCertificate C D cert = 0 := by
  induction cert with
  | nil => rfl
  | cons term tail ih =>
      rw [expectedCertificate_cons,
        hzero term (by simp), smul_zero]
      simpa using ih (by
        intro source hsource
        exact hzero source (by simp [hsource]))

@[simp]
theorem expectedWord_central_long (m : Fin D.q)
    (head : CollectionLetter C D) (tail : List (CollectionLetter C D)) :
    expectedWord C D (.central m :: head :: tail) = 0 := by
  cases head <;> simp [expectedWord, wordCoordinate, relationClass]

/-- The coordinate evaluation of the exact difference expansion of a word
of central generators retains precisely its linear singleton terms. -/
theorem expectedCertificate_deltaProductCert_central
    (indices : List (Fin D.q)) :
    expectedCertificate C D
        (deltaProductCert
          (indices.map (BasicLetter.central : Fin D.q → CollectionLetter C D))) =
      relationClass C D
        ((indices.map fun m =>
          CoordinateModule.centralElement C D (D.generator m)).sum) := by
  induction indices with
  | nil => simp [deltaProductCert, relationClass]
  | cons m tail ih =>
      have hproduct : expectedCertificate C D
          (Certificate.product [(1, [.central m])]
            (deltaProductCert
              (tail.map (BasicLetter.central :
                Fin D.q → CollectionLetter C D)))) = 0 := by
        apply expectedCertificate_eq_zero_of_allWords C D
        intro term hterm
        simp only [Certificate.product, List.mem_flatMap, List.mem_map] at hterm
        rcases hterm with ⟨left, hleft, right, hright, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hleft
        subst left
        rcases right with ⟨coefficient, rightWord⟩
        have hnonempty := (allWords_deltaProductCert
          (word := tail.map (BasicLetter.central :
            Fin D.q → CollectionLetter C D))
          (P := fun _ => True) (by simp)) (coefficient, rightWord) hright |>.1
        cases rightWord with
        | nil => exact (hnonempty rfl).elim
        | cons head rest =>
            simpa using expectedWord_central_long C D m head rest
      simp only [List.map_cons, deltaProductCert, expectedCertificate_append,
        expectedCertificate_cons, expectedCertificate_nil, one_smul,
        expectedWord_central, ih, hproduct, add_zero]
      simp only [List.sum_cons]
      exact (map_add (relationSubmodule C D).mkQ _ _).symm

theorem exists_central_indices_of_all
    (word : List (CollectionLetter C D))
    (hcentral : ∀ l ∈ word, ∃ m : Fin D.q, l = .central m) :
    ∃ indices : List (Fin D.q),
      word = indices.map
        (BasicLetter.central : Fin D.q → CollectionLetter C D) := by
  induction word with
  | nil => exact ⟨[], rfl⟩
  | cons head tail ih =>
      obtain ⟨m, rfl⟩ := hcentral head (by simp)
      obtain ⟨indices, hindices⟩ := ih (by
        intro l hl
        exact hcentral l (by simp [hl]))
      exact ⟨m :: indices, by simp [hindices]⟩

theorem sum_centralGeneratorElements (indices : List (Fin D.q)) :
    (indices.map fun m =>
        CoordinateModule.centralElement C D (D.generator m)).sum =
      CoordinateModule.centralElement C D
        ((indices.map D.generator).prod) := by
  induction indices with
  | nil => simp
  | cons m tail ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      rw [CoordinateModule.centralElement_mul, ih]

/-- H3's central core: the exact normal difference certificate of an actual
fourth-layer element has the expected value given by its genuine central
coordinate. -/
theorem expectedCertificate_normalDifference_gamma4 (h : gamma G 4) :
    expectedCertificate C D (normalDifferenceCert C D (h : G)) =
      relationClass C D (CoordinateModule.centralElement C D h) := by
  let word := normalCollectionWord C D (h : G)
  have hcentral : ∀ l ∈ word, ∃ m : Fin D.q, l = .central m := by
    intro l hl
    have hw := normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
      (by omega : 4 ≤ 4) h.2 l hl
    cases l with
    | x i => simp [collectionLetterWeight] at hw
    | y k => simp [collectionLetterWeight] at hw
    | z l => simp [collectionLetterWeight] at hw
    | central m => exact ⟨m, rfl⟩
  obtain ⟨indices, hword⟩ := exists_central_indices_of_all C D word hcentral
  have hprod : (indices.map D.generator).prod = h := by
    apply Subtype.ext
    have heval := prod_normalCollectionWord C D (h : G)
    dsimp only [word] at hword
    rw [hword] at heval
    simpa [List.map_map, collectionLetterValue] using heval
  rw [normalDifferenceCert, show normalCollectionWord C D (h : G) =
      indices.map (BasicLetter.central : Fin D.q → CollectionLetter C D) by
        exact hword]
  rw [expectedCertificate_deltaProductCert_central,
    sum_centralGeneratorElements, hprod]

theorem expectedWord_replicate_z_eq_zero (l : Fin C.r) (n : ℕ)
    (hn : 2 ≤ n) :
    expectedWord C D (List.replicate n (.z l)) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero => omega
      | succ n =>
          simp only [List.replicate_succ]
          simp [expectedWord, wordCoordinate, relationClass]

theorem expectedCertificate_nonlinearLowerBinomial_z_eq_zero
    (l : Fin C.r) (m : ℕ) :
    expectedCertificate C D (nonlinearLowerBinomialCert (.z l) m) = 0 := by
  apply expectedCertificate_eq_zero_of_allWords C D
  intro term hterm
  simp only [nonlinearLowerBinomialCert, List.mem_map] at hterm
  rcases hterm with ⟨k, _hk, rfl⟩
  exact expectedWord_replicate_z_eq_zero C D l (k + 2) (by omega)

/-- The full-power certificate with its linear binomial term split out
literally.  This ordering is convenient for coordinate evaluation. -/
noncomputable def splitPowerReplacement (selected : CollectionLetter C D) :
    Certificate.Cert (CollectionLetter C D) :=
  higherPowerCert C D selected ++
    [(-(collectionLetterModulus C D selected : ℤ), [selected])] ++
    Certificate.scale (-1)
      (nonlinearLowerBinomialCert selected
        (collectionLetterModulus C D selected))

theorem eval_splitPowerReplacement (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D) :
    Certificate.eval
        (fun l => delta G (collectionLetterValue C D l))
        (splitPowerReplacement C D selected) =
      delta G (collectionLetterValue C D selected) ^
        collectionLetterModulus C D selected := by
  rw [splitPowerReplacement, Certificate.eval_append,
    Certificate.eval_append, Certificate.eval_cons, Certificate.eval_nil,
    Certificate.eval_scale, eval_higherPowerCert C D hclass,
    eval_nonlinearLowerBinomialCert]
  have hm := collectionLetterModulus_ge_two C D selected
  have hfull := delta_pow_eq_power_delta_sub_lower
    (collectionLetterValue C D selected)
    (by omega : 1 ≤ collectionLetterModulus C D selected)
  rw [lowerBinomial_eq_linear_add_nonlinear _ hm] at hfull
  simp only [Certificate.evalWord_cons, Certificate.evalWord_nil, mul_one,
    add_zero]
  calc
    delta G (collectionLetterValue C D selected ^
          collectionLetterModulus C D selected) +
        (-(collectionLetterModulus C D selected : ℤ)) •
          delta G (collectionLetterValue C D selected) +
        (-1 : ℤ) • nonlinearLowerBinomial
          (delta G (collectionLetterValue C D selected))
          (collectionLetterModulus C D selected) =
      delta G (collectionLetterValue C D selected ^
          collectionLetterModulus C D selected) -
        ((collectionLetterModulus C D selected : ℤ) •
          delta G (collectionLetterValue C D selected) +
        nonlinearLowerBinomial
          (delta G (collectionLetterValue C D selected))
          (collectionLetterModulus C D selected)) := by module
    _ = delta G (collectionLetterValue C D selected) ^
        collectionLetterModulus C D selected := hfull.symm

theorem expectedCertificate_splitPowerReplacement_z (l : Fin C.r) :
    expectedCertificate C D (splitPowerReplacement C D (.z l)) =
      relationClass C D
        (CoordinateModule.centralElement C D (zPowerRemainder C l)) -
      (C.f l : ℤ) •
        relationClass C D (CoordinateModule.freeZUnit C D l) := by
  have hhigher : higherPowerCert C D (.z l) =
      normalDifferenceCert C D (zPowerRemainder C l : G) := by
    simp [higherPowerCert, normalDifferenceCert, collectionLetterWeight,
      collectionLetterValue, collectionLetterModulus, zPowerRemainder]
  rw [splitPowerReplacement, expectedCertificate_append,
    expectedCertificate_append, hhigher,
    expectedCertificate_normalDifference_gamma4,
    expectedCertificate_cons, expectedCertificate_nil,
    expectedCertificate_scale,
    expectedCertificate_nonlinearLowerBinomial_z_eq_zero,
    smul_zero, add_zero]
  simp only [collectionLetterModulus, expectedWord_freeZ]
  simp only [add_zero]
  module

theorem expectedCertificate_splitPowerReplacement_z_eq_zero (l : Fin C.r) :
    expectedCertificate C D (splitPowerReplacement C D (.z l)) = 0 := by
  rw [expectedCertificate_splitPowerReplacement_z]
  have hrel : relationClass C D (relationI C D l) = 0 := by
    exact (Submodule.Quotient.mk_eq_zero (relationSubmodule C D)).2
      (relationI_mem_relationSubmodule C D l)
  rw [relationI, relationClass, map_sub, map_zsmul] at hrel
  calc
    (relationSubmodule C D).mkQ
          (CoordinateModule.centralElement C D (zPowerRemainder C l)) -
        (C.f l : ℤ) •
          (relationSubmodule C D).mkQ
            (CoordinateModule.freeZUnit C D l) =
      -((C.f l : ℤ) •
          (relationSubmodule C D).mkQ
            (CoordinateModule.freeZUnit C D l) -
        (relationSubmodule C D).mkQ
          (CoordinateModule.centralElement C D (zPowerRemainder C l))) := by
            abel
    _ = 0 := by rw [hrel, neg_zero]

theorem allWords_deltaProductCert_ordered
    (word : List (CollectionLetter C D)) (hordered : OrderedWord word) :
    Certificate.AllWords OrderedWord (deltaProductCert word) := by
  induction word with
  | nil => simp [deltaProductCert, Certificate.AllWords]
  | cons head tail ih =>
      have hs := List.pairwise_cons.mp hordered
      have ihTail := ih hs.2
      have hletters := allWords_deltaProductCert
        (word := tail) (P := fun l => l ∈ tail) (by simp)
      intro term hterm
      simp only [deltaProductCert] at hterm
      rcases List.mem_append.mp hterm with hterm | hproduct
      · rcases List.mem_append.mp hterm with hsingle | htail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsingle
          subst term
          simp [OrderedWord]
        · exact ihTail term htail
      · simp only [Certificate.product, List.mem_flatMap,
          List.mem_map] at hproduct
        rcases hproduct with ⟨left, hleft, right, hright, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hleft
        subst left
        change OrderedWord (head :: right.2)
        change List.Pairwise (fun a b => a ≤ b) (head :: right.2)
        rw [List.pairwise_cons]
        refine ⟨?_, ihTail right hright⟩
        intro l hl
        exact hs.1 l ((hletters right hright).2 l hl)

theorem sum_map_orderedPowerWord_nsmul {I A B : Type*}
    [Fintype I] [LinearOrder I] [AddCommMonoid B]
    (g : I → A) (a : I → ℕ) (f : A → B) :
    ((orderedPowerWord g a).map f).sum = ∑ i, a i • f (g i) := by
  unfold orderedPowerWord
  have hcalc : ∀ indices : List I,
      ((indices.flatMap fun i => List.replicate (a i) (g i)).map f).sum =
        (indices.map fun i => a i • f (g i)).sum := by
    intro indices
    induction indices with
    | nil => simp
    | cons head tail ih => simp [ih]
  rw [hcalc]
  have hp := (Finset.sort_perm_toList (fun x y : I => x ≤ y)
    (Finset.univ : Finset I)).map (fun i => a i • f (g i))
  rw [hp.sum_eq]
  simp

theorem sum_range_eq_first_two_of_tail_zero {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (n : ℕ) (htail : ∀ k, 2 ≤ k → f k = 0) :
    (∑ k ∈ Finset.range n, f k) =
      (if 0 < n then f 0 else 0) + (if 1 < n then f 1 else 0) := by
  rcases n with _ | _ | n
  · simp
  · simp
  · have hmain : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 2), f k) =
        f 0 + f 1 := by
      intro n
      induction n with
      | zero => norm_num [Finset.sum_range_succ]
      | succ n ih =>
          rw [show Nat.succ n + 2 = (n + 2) + 1 by omega,
            Finset.sum_range_succ, ih, htail (n + 2) (by omega), add_zero]
    simpa using hmain n

noncomputable def xzLetterClass (i : Fin C.s) :
    CollectionLetter C D → PresentationQuotient C D
  | .z l => relationClass C D (CoordinateModule.xzUnit C D i l)
  | _ => 0

noncomputable def xyOrZLetterClass (i : Fin C.s) :
    CollectionLetter C D → PresentationQuotient C D
  | .y k => relationClass C D (CoordinateModule.mixedUnit C D i k)
  | .z l => relationClass C D (CoordinateModule.xzUnit C D i l)
  | _ => 0

/-- With one fixed outside X, the difference expansion of a word containing
only Z and central letters contributes exactly its linear Z singletons. -/
theorem expectedCertificate_context_x_deltaProduct_zcentral
    (i : Fin C.s) (word : List (CollectionLetter C D))
    (hletters : ∀ l ∈ word, (∃ z, l = .z z) ∨ (∃ m, l = .central m)) :
    expectedCertificate C D
        (Certificate.context [.x i] [] (deltaProductCert word)) =
      (word.map (xzLetterClass C D i)).sum := by
  induction word with
  | nil => simp [deltaProductCert, Certificate.context]
  | cons head tail ih =>
      have hhead := hletters head (by simp)
      have htail : ∀ l ∈ tail,
          (∃ z, l = .z z) ∨ (∃ m, l = .central m) := by
        intro l hl
        exact hletters l (by simp [hl])
      have ihTail := ih htail
      have hproduct : expectedCertificate C D
          (Certificate.context [.x i] []
            (Certificate.product [(1, [head])]
              (deltaProductCert tail))) = 0 := by
        apply expectedCertificate_eq_zero_of_allWords C D
        intro term hterm
        simp only [Certificate.context, List.mem_map] at hterm
        rcases hterm with ⟨source, hsource, rfl⟩
        simp only [Certificate.product, List.mem_flatMap,
          List.mem_map] at hsource
        rcases hsource with ⟨left, hleft, right, hright, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hleft
        subst left
        rcases right with ⟨coefficient, rightWord⟩
        have hnonempty := (allWords_deltaProductCert
          (word := tail) (P := fun _ => True) (by simp))
            (coefficient, rightWord) hright |>.1
        cases rightWord with
        | nil => exact (hnonempty rfl).elim
        | cons next rest =>
            rcases hhead with ⟨z, rfl⟩ | ⟨m, rfl⟩ <;>
              cases next <;>
              simp [expectedWord, wordCoordinate, relationClass]
      have hsingle : expectedWord C D [.x i, head] = xzLetterClass C D i head := by
        rcases hhead with ⟨z, rfl⟩ | ⟨m, rfl⟩
        · rfl
        · simp [expectedWord, wordCoordinate, relationClass, xzLetterClass]
      simp only [deltaProductCert, Certificate.context,
        List.map_append, List.map_cons, List.map_nil, List.append_nil,
        expectedCertificate_append, expectedCertificate_cons,
        expectedCertificate_nil, one_smul, List.sum_cons, add_zero]
      have htailContext :
          (deltaProductCert tail).map
              (fun term => (term.1, [.x i] ++ term.2)) =
            Certificate.context [.x i] [] (deltaProductCert tail) := by
        simp [Certificate.context]
      have hproductContext :
          (Certificate.product [(1, [head])] (deltaProductCert tail)).map
              (fun term => (term.1, [.x i] ++ term.2)) =
            Certificate.context [.x i] []
              (Certificate.product [(1, [head])] (deltaProductCert tail)) := by
        simp [Certificate.context]
      rw [htailContext, hproductContext, ihTail, hproduct]
      simpa using congrArg (fun x => x + (tail.map (xzLetterClass C D i)).sum)
        hsingle

theorem expectedCertificate_context_x_higherPower_y
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) (k : Fin C.t) :
    expectedCertificate C D
        (Certificate.context [.x i] [] (higherPowerCert C D (.y k))) =
      relationClass C D (DeltaXZ C D k i) := by
  have hexponent : collectionExponent C D (C.y k ^ C.e k) =
      yPowerBasicExponent C D k := by
    apply (basicGroupWordEquiv C D).injective
    change basicGroupWord C D (collectionExponent C D (C.y k ^ C.e k)) =
      basicGroupWord C D (yPowerBasicExponent C D k)
    rw [basicGroupWord_collectionExponent,
      basicGroupWord_yPowerBasicExponent C D hclass]
  have hletters : ∀ l ∈ collectionWord C D (yPowerBasicExponent C D k),
      (∃ z, l = .z z) ∨ (∃ m, l = .central m) := by
    intro l hl
    simp only [collectionWord, yPowerBasicExponent,
      zeroBasicExponent_xExp, zeroBasicExponent_yExp,
      
      List.mem_append] at hl
    simp [orderedPowerWord] at hl
    rcases hl with hl | hl
    · rcases hl with ⟨z, _hz, rfl⟩
      exact Or.inl ⟨z, rfl⟩
    · rcases hl with ⟨m, _hm, rfl⟩
      exact Or.inr ⟨m, rfl⟩
  rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
  simp only [collectionLetterValue, collectionLetterModulus]
  rw [normalCollectionWord, hexponent,
    expectedCertificate_context_x_deltaProduct_zcentral C D i _ hletters]
  rw [collectionWord]
  have hx : orderedPowerWord
      (BasicLetter.x : Fin C.s → CollectionLetter C D)
      (fun a => ((yPowerBasicExponent C D k).xExp a).val) = [] := by
    simp [yPowerBasicExponent, orderedPowerWord]
  have hy : orderedPowerWord
      (BasicLetter.y : Fin C.t → CollectionLetter C D)
      (fun a => ((yPowerBasicExponent C D k).yExp a).val) = [] := by
    simp [yPowerBasicExponent, orderedPowerWord]
  have hcentralZero :
      ((orderedPowerWord
        (BasicLetter.central : Fin D.q → CollectionLetter C D)
        (fun m => ((yPowerBasicExponent C D k).centralExp m).val)).map
        (xzLetterClass C D i)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨letter, hletter, rfl⟩
    rcases List.mem_flatMap.mp hletter with ⟨m, _hm, hrep⟩
    have : letter = .central m := List.eq_of_mem_replicate hrep
    subst letter
    rfl
  rw [hx, hy]
  simp only [List.nil_append, List.map_append, List.sum_append]
  rw [sum_map_orderedPowerWord_nsmul, hcentralZero, add_zero]
  rw [DeltaXZ, relationClass, map_sum]
  apply Finset.sum_congr rfl
  intro l _hl
  simp only [yPowerBasicExponent, boundedIntFin, xzLetterClass]
  rw [← natCast_zsmul]
  rw [relationClass, ← map_zsmul]
  rw [Int.toNat_of_nonneg (C.delta_nonneg k l)]

/-- With one fixed outside X, a difference product in Y, Z, and central
letters contributes only its singleton Y and Z terms in weights at most
four. -/
theorem expectedCertificate_context_x_deltaProduct_yzcentral
    (i : Fin C.s) (word : List (CollectionLetter C D))
    (hletters : ∀ l ∈ word, (∃ k, l = .y k) ∨
      (∃ z, l = .z z) ∨ (∃ m, l = .central m)) :
    expectedCertificate C D
        (Certificate.context [.x i] [] (deltaProductCert word)) =
      (word.map (xyOrZLetterClass C D i)).sum := by
  induction word with
  | nil => simp [deltaProductCert, Certificate.context]
  | cons head tail ih =>
      have hhead := hletters head (by simp)
      have htail : ∀ l ∈ tail, (∃ k, l = .y k) ∨
          (∃ z, l = .z z) ∨ (∃ m, l = .central m) := by
        intro l hl
        exact hletters l (by simp [hl])
      have ihTail := ih htail
      have hproduct : expectedCertificate C D
          (Certificate.context [.x i] []
            (Certificate.product [(1, [head])]
              (deltaProductCert tail))) = 0 := by
        apply expectedCertificate_eq_zero_of_allWords C D
        intro term hterm
        simp only [Certificate.context, List.mem_map] at hterm
        rcases hterm with ⟨source, hsource, rfl⟩
        simp only [Certificate.product, List.mem_flatMap,
          List.mem_map] at hsource
        rcases hsource with ⟨left, hleft, right, hright, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hleft
        subst left
        rcases right with ⟨coefficient, rightWord⟩
        have hnonempty := (allWords_deltaProductCert
          (word := tail) (P := fun _ => True) (by simp))
            (coefficient, rightWord) hright |>.1
        cases rightWord with
        | nil => exact (hnonempty rfl).elim
        | cons next rest =>
            simp only [List.singleton_append,
              List.append_nil]
            apply expectedWord_eq_zero_of_weight_ge_five C D
            have hnext := htail next
              ((allWords_deltaProductCert
                (word := tail) (P := fun l => l ∈ tail) (by simp))
                  (coefficient, next :: rest) hright |>.2 next (by simp))
            rcases hhead with ⟨k, rfl⟩ | ⟨z, rfl⟩ | ⟨m, rfl⟩ <;>
              rcases hnext with ⟨k', rfl⟩ | ⟨z', rfl⟩ | ⟨m', rfl⟩ <;>
              simp [Certificate.weight, collectionLetterWeight] <;> omega
      have hsingle : expectedWord C D [.x i, head] =
          xyOrZLetterClass C D i head := by
        rcases hhead with ⟨k, rfl⟩ | ⟨z, rfl⟩ | ⟨m, rfl⟩
        · rfl
        · rfl
        · simp [expectedWord, wordCoordinate, relationClass,
            xyOrZLetterClass]
      simp only [deltaProductCert, Certificate.context,
        List.map_append, List.map_cons, List.map_nil, List.append_nil,
        expectedCertificate_append, expectedCertificate_cons,
        expectedCertificate_nil, one_smul, List.sum_cons, add_zero]
      have htailContext :
          (deltaProductCert tail).map
              (fun term => (term.1, [.x i] ++ term.2)) =
            Certificate.context [.x i] [] (deltaProductCert tail) := by
        simp [Certificate.context]
      have hproductContext :
          (Certificate.product [(1, [head])] (deltaProductCert tail)).map
              (fun term => (term.1, [.x i] ++ term.2)) =
            Certificate.context [.x i] []
              (Certificate.product [(1, [head])]
                (deltaProductCert tail)) := by
        simp [Certificate.context]
      rw [htailContext, hproductContext, ihTail, hproduct]
      simpa using congrArg
        (fun x => x + (tail.map (xyOrZLetterClass C D i)).sum) hsingle

/-- The higher-power body of `x_j` contributes the structural mixed and XZ
coordinates when prefixed by `X_i`. -/
theorem expectedCertificate_context_x_higherPower_x
    (hclass : gamma G 5 = ⊥) (i j : Fin C.s) :
    expectedCertificate C D
        (Certificate.context [.x i] [] (higherPowerCert C D (.x j))) =
      relationClass C D (Bmixed C D j i + Cxz C D j i) := by
  have hexponent : collectionExponent C D (C.x j ^ C.d j) =
      xPowerBasicExponent C D j := by
    apply (basicGroupWordEquiv C D).injective
    change basicGroupWord C D (collectionExponent C D (C.x j ^ C.d j)) =
      basicGroupWord C D (xPowerBasicExponent C D j)
    rw [basicGroupWord_collectionExponent,
      basicGroupWord_xPowerBasicExponent C D hclass]
  have hletters : ∀ l ∈ collectionWord C D (xPowerBasicExponent C D j),
      (∃ k, l = .y k) ∨ (∃ z, l = .z z) ∨
        (∃ m, l = .central m) := by
    have hx : orderedPowerWord
        (BasicLetter.x : Fin C.s → CollectionLetter C D)
        (fun a => ((xPowerBasicExponent C D j).xExp a).val) = [] := by
      simp [xPowerBasicExponent, orderedPowerWord]
    intro l hl
    rw [collectionWord, hx] at hl
    simp only [List.nil_append, List.mem_append] at hl
    rcases hl with (hy | hz) | hc
    · rcases List.mem_flatMap.mp hy with ⟨k, _hk, hrep⟩
      exact Or.inl ⟨k, List.eq_of_mem_replicate hrep⟩
    · rcases List.mem_flatMap.mp hz with ⟨z, _hz, hrep⟩
      exact Or.inr (Or.inl ⟨z, List.eq_of_mem_replicate hrep⟩)
    · rcases List.mem_flatMap.mp hc with ⟨m, _hm, hrep⟩
      exact Or.inr (Or.inr ⟨m, List.eq_of_mem_replicate hrep⟩)
  rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
  simp only [collectionLetterValue, collectionLetterModulus]
  rw [normalCollectionWord, hexponent,
    expectedCertificate_context_x_deltaProduct_yzcentral C D i _ hletters]
  rw [collectionWord]
  have hx : orderedPowerWord
      (BasicLetter.x : Fin C.s → CollectionLetter C D)
      (fun a => ((xPowerBasicExponent C D j).xExp a).val) = [] := by
    simp [xPowerBasicExponent, orderedPowerWord]
  have hcentralZero :
      ((orderedPowerWord
        (BasicLetter.central : Fin D.q → CollectionLetter C D)
        (fun m => ((xPowerBasicExponent C D j).centralExp m).val)).map
        (xyOrZLetterClass C D i)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hxmem
    rcases List.mem_map.mp hxmem with ⟨letter, hletter, rfl⟩
    rcases List.mem_flatMap.mp hletter with ⟨m, _hm, hrep⟩
    have : letter = .central m := List.eq_of_mem_replicate hrep
    subst letter
    rfl
  rw [hx]
  simp only [List.nil_append, List.map_append, List.sum_append]
  rw [sum_map_orderedPowerWord_nsmul,
    sum_map_orderedPowerWord_nsmul, hcentralZero, add_zero]
  rw [Bmixed, Cxz, relationClass, map_add, map_sum, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _hk
    simp only [xPowerBasicExponent, boundedIntFin, xyOrZLetterClass]
    rw [← natCast_zsmul, relationClass, ← map_zsmul]
    rw [Int.toNat_of_nonneg (C.b_nonneg j k)]
  · apply Finset.sum_congr rfl
    intro l _hl
    simp only [xPowerBasicExponent, boundedIntFin, xyOrZLetterClass]
    rw [← natCast_zsmul, relationClass, ← map_zsmul]
    rw [Int.toNat_of_nonneg (C.c_nonneg j l)]

/-- Only the quadratic and cubic powers can contribute to the expected
coordinate of the nonlinear binomial tail in an outside-X context. -/
theorem expectedCertificate_context_x_nonlinearLowerBinomial_x
    (i j : Fin C.s) (hij : i ≤ j) (m : ℕ) :
    expectedCertificate C D
        (Certificate.context [.x i] []
          (nonlinearLowerBinomialCert (.x j) m)) =
      (if 0 < m - 2 then
        binomZ m 2 • relationClass C D
          (CoordinateModule.cubicUnit C D
            (WeakTriple.mk i j j hij le_rfl)) else 0) +
      (if 1 < m - 2 then
        binomZ m 3 • relationClass C D
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.mk i j j j hij le_rfl le_rfl)) else 0) := by
  simp only [nonlinearLowerBinomialCert, Certificate.context, List.map_map,
    expectedCertificate]
  let f : ℕ → PresentationQuotient C D :=
    ((fun term : ℤ × List (CollectionLetter C D) =>
        term.1 • expectedWord C D term.2) ∘
      (fun term : ℤ × List (CollectionLetter C D) =>
        (term.1, [.x i] ++ term.2 ++ [])) ∘
      fun n => ((Nat.choose m (n + 2) : ℤ),
        List.replicate (n + 2) (.x j)))
  change (((Finset.range (m - 2)).toList.map f).sum) = _
  rw [Finset.sum_map_toList,
    sum_range_eq_first_two_of_tail_zero f (m - 2)]
  · have hf0 : f 0 = binomZ m 2 • relationClass C D
        (CoordinateModule.cubicUnit C D
          (WeakTriple.mk i j j hij le_rfl)) := by
      simp [f, binomZ, expectedWord_cubic, hij]
    have hf1 : f 1 = binomZ m 3 • relationClass C D
        (CoordinateModule.quarticUnit C D
          (WeakQuadruple.mk i j j j hij le_rfl le_rfl)) := by
      simp [f, binomZ, expectedWord_quartic, hij]
    rw [hf0, hf1]
  · intro n hn
    dsimp [f]
    rw [expectedWord_eq_zero_of_weight_ge_five C D, smul_zero]
    simp [Certificate.weight, collectionLetterWeight]
    omega

/-- Relation II is exactly the coordinate cancellation for the nonlinear
full-power replacement of a later X-letter in one outside-X context. -/
theorem expectedCertificate_context_x_nonlinearPowerReplacement_x
    (hclass : gamma G 5 = ⊥) (i j : Fin C.s) (hij : i < j) :
    expectedCertificate C D
        (Certificate.context [.x i] []
          (nonlinearPowerReplacement C D (.x j))) =
      (C.dRatio i j : ℤ) • relationClass C D
          (scaledQuadraticCoordinate C D
            (WeakPair.mk i j hij.le)) +
        expectedWord C D ([.x i] ++ List.replicate (C.d j) (.x j)) := by
  rw [show Certificate.context [.x i] []
      (nonlinearPowerReplacement C D (.x j)) =
        Certificate.context [.x i] [] (higherPowerCert C D (.x j)) ++
        Certificate.scale (-1)
          (Certificate.context [.x i] []
            (nonlinearLowerBinomialCert (.x j) (C.d j))) by
    simp [nonlinearPowerReplacement, Certificate.context,
      Certificate.scale, collectionLetterModulus]]
  rw [expectedCertificate_append, expectedCertificate_scale,
    expectedCertificate_context_x_higherPower_x C D hclass i j,
    expectedCertificate_context_x_nonlinearLowerBinomial_x C D i j hij.le]
  have hrel : relationClass C D
      (relationII C D (StrictPair.mk i j hij)) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relationSubmodule C D)).2
      (relationII_mem_relationSubmodule C D (StrictPair.mk i j hij))
  rw [relationII_eq_alternate_sub_scaledQuadraticCoordinate] at hrel
  simp only [relationClass, map_sub, map_add, map_zsmul,
    map_neg, neg_smul] at hrel
  have hrelEq :
      relationClass C D (Bmixed C D j i + Cxz C D j i) -
          binomZ (C.d j) 2 • relationClass C D
            (CoordinateModule.cubicUnit C D
              (WeakTriple.ijj i j hij)) -
          binomZ (C.d j) 3 • relationClass C D
            (CoordinateModule.quarticUnit C D
              (WeakQuadruple.ijjj i j hij.le)) =
        (C.dRatio i j : ℤ) • relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le)) := by
    apply sub_eq_zero.mp
    simp only [relationClass, map_add, ]
    calc
      (relationSubmodule C D).mkQ (Bmixed C D j i) +
              (relationSubmodule C D).mkQ (Cxz C D j i) -
            binomZ (C.d j) 2 •
              (relationSubmodule C D).mkQ
                (CoordinateModule.cubicUnit C D
                  (WeakTriple.ijj i j hij)) -
          binomZ (C.d j) 3 •
            (relationSubmodule C D).mkQ
              (CoordinateModule.quarticUnit C D
                (WeakQuadruple.ijjj i j hij.le)) -
        (C.dRatio i j : ℤ) •
          (relationSubmodule C D).mkQ
            (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le)) =
          -(binomZ (C.d j) 2 •
              (relationSubmodule C D).mkQ
                (CoordinateModule.cubicUnit C D
                  (WeakTriple.ijj i j hij))) -
            binomZ (C.d j) 3 •
              (relationSubmodule C D).mkQ
                (CoordinateModule.quarticUnit C D
                  (WeakQuadruple.ijjj i j hij.le)) +
            (relationSubmodule C D).mkQ (Bmixed C D j i) +
            (relationSubmodule C D).mkQ (Cxz C D j i) -
            (C.dRatio i j : ℤ) •
              (relationSubmodule C D).mkQ
                (scaledQuadraticCoordinate C D
                  (WeakPair.mk i j hij.le)) := by abel
      _ = 0 := by
        simpa only [StrictPair.i, StrictPair.j, StrictPair.mk,
          WeakPair.mk] using hrel
  have hd := C.d_ge_two j
  rcases eq_or_lt_of_le hd with hd2 | hd2
  · have hd' : C.d j = 2 := by omega
    have hc2 : binomZ (C.d j) 2 = 1 := by simp [hd', binomZ]
    have hc3 : binomZ (C.d j) 3 = 0 := by simp [hd', binomZ]
    rw [hc2, hc3] at hrelEq
    simp only [one_smul, zero_smul, sub_zero] at hrelEq
    have hword : expectedWord C D
        ([.x i] ++ List.replicate (C.d j) (.x j)) =
        relationClass C D (CoordinateModule.cubicUnit C D
          (WeakTriple.ijj i j hij)) := by
      simpa [hd'] using expectedWord_cubic C D i j j hij.le le_rfl
    rw [show C.d j - 2 = 0 by omega, hword]
    simp only [lt_self_iff_false, Nat.not_lt_zero, if_false, smul_zero,
      add_zero]
    calc
      relationClass C D (Bmixed C D j i + Cxz C D j i) =
          (relationClass C D (Bmixed C D j i + Cxz C D j i) -
            relationClass C D (CoordinateModule.cubicUnit C D
              (WeakTriple.ijj i j hij))) +
            relationClass C D (CoordinateModule.cubicUnit C D
              (WeakTriple.ijj i j hij)) := by abel
      _ = _ := congrArg (fun x => x + relationClass C D
        (CoordinateModule.cubicUnit C D (WeakTriple.ijj i j hij))) hrelEq
  · rcases eq_or_lt_of_le (show 3 ≤ C.d j by omega) with hd3 | hd3
    · have hd' : C.d j = 3 := by omega
      have hc2 : binomZ (C.d j) 2 = 3 := by simp [hd', binomZ]
      have hc3 : binomZ (C.d j) 3 = 1 := by simp [hd', binomZ]
      rw [hc2, hc3] at hrelEq
      simp only [one_smul] at hrelEq
      have hword : expectedWord C D
          ([.x i] ++ List.replicate (C.d j) (.x j)) =
          relationClass C D (CoordinateModule.quarticUnit C D
            (WeakQuadruple.ijjj i j hij.le)) := by
        simpa [hd'] using
          expectedWord_quartic C D i j j j hij.le le_rfl le_rfl
      rw [show C.d j - 2 = 1 by omega, hword]
      simp only [Nat.zero_lt_succ, if_true, lt_self_iff_false, if_false,
        add_zero]
      rw [hc2]
      simp only [neg_smul, one_smul]
      calc
        relationClass C D (Bmixed C D j i + Cxz C D j i) +
              -((3 : ℤ) • relationClass C D (CoordinateModule.cubicUnit C D
                (WeakTriple.ijj i j hij))) =
            (relationClass C D (Bmixed C D j i + Cxz C D j i) -
                3 • relationClass C D (CoordinateModule.cubicUnit C D
                  (WeakTriple.ijj i j hij)) -
                relationClass C D (CoordinateModule.quarticUnit C D
                  (WeakQuadruple.ijjj i j hij.le))) +
              relationClass C D (CoordinateModule.quarticUnit C D
                (WeakQuadruple.ijjj i j hij.le)) := by abel
        _ = _ := congrArg (fun x => x + relationClass C D
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.ijjj i j hij.le))) hrelEq
    · have hd4 : 4 ≤ C.d j := by omega
      have hword : expectedWord C D
          ([.x i] ++ List.replicate (C.d j) (.x j)) = 0 := by
        apply expectedWord_eq_zero_of_weight_ge_five C D
        simp [Certificate.weight, collectionLetterWeight]
        omega
      rw [hword, add_zero]
      simp only [show 0 < C.d j - 2 by omega,
        show 1 < C.d j - 2 by omega, if_pos]
      calc
        relationClass C D (Bmixed C D j i + Cxz C D j i) +
              (-1 : ℤ) •
                (binomZ (C.d j) 2 • relationClass C D
                    (CoordinateModule.cubicUnit C D
                      (WeakTriple.ijj i j hij)) +
                  binomZ (C.d j) 3 • relationClass C D
                    (CoordinateModule.quarticUnit C D
                      (WeakQuadruple.ijjj i j hij.le))) =
            relationClass C D (Bmixed C D j i + Cxz C D j i) -
              binomZ (C.d j) 2 • relationClass C D
                (CoordinateModule.cubicUnit C D
                  (WeakTriple.ijj i j hij)) -
              binomZ (C.d j) 3 • relationClass C D
                (CoordinateModule.quarticUnit C D
                  (WeakQuadruple.ijjj i j hij.le)) := by
                    simp only [neg_smul, smul_add]
                    abel
        _ = _ := hrelEq

/-- Diagonal analogue of H13/H14: no commutator relation is needed because
the diagonal scaled-quadratic coordinate was defined by this expansion. -/
theorem expectedCertificate_context_x_nonlinearPowerReplacement_x_diag
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) :
    expectedCertificate C D
        (Certificate.context [.x i] []
          (nonlinearPowerReplacement C D (.x i))) =
      relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.ii i)) +
        expectedWord C D ([.x i] ++ List.replicate (C.d i) (.x i)) := by
  rw [show Certificate.context [.x i] []
      (nonlinearPowerReplacement C D (.x i)) =
        Certificate.context [.x i] [] (higherPowerCert C D (.x i)) ++
        Certificate.scale (-1)
          (Certificate.context [.x i] []
            (nonlinearLowerBinomialCert (.x i) (C.d i))) by
    simp [nonlinearPowerReplacement, Certificate.context,
      Certificate.scale, collectionLetterModulus]]
  rw [expectedCertificate_append, expectedCertificate_scale,
    expectedCertificate_context_x_higherPower_x C D hclass i i,
    expectedCertificate_context_x_nonlinearLowerBinomial_x C D i i le_rfl]
  have hF : relationClass C D
      (scaledQuadraticCoordinate C D (WeakPair.ii i)) =
      -(binomZ (C.d i) 2 • relationClass C D
          (CoordinateModule.cubicUnit C D
            (WeakTriple.mk i i i le_rfl (WeakPair.ii i).2))) -
        binomZ (C.d i) 3 • relationClass C D
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.iiij i i (WeakPair.ii i).2)) +
        relationClass C D (Bmixed C D i i + Cxz C D i i) := by
    rw [relationClass]
    simp only [scaledQuadraticCoordinate, WeakPair.ii, WeakPair.i,
      WeakPair.j, WeakPair.mk, dif_neg (lt_irrefl i), add_zero,
      map_add, map_sub, map_zsmul]
    simp only [relationClass, map_add, neg_smul]
    abel
  rw [hF]
  have hd := C.d_ge_two i
  rcases eq_or_lt_of_le hd with hd2 | hd2
  · have hd' : C.d i = 2 := by omega
    have hc2 : binomZ (C.d i) 2 = 1 := by simp [hd', binomZ]
    have hc3 : binomZ (C.d i) 3 = 0 := by simp [hd', binomZ]
    have hword : expectedWord C D
        ([.x i] ++ List.replicate (C.d i) (.x i)) =
        relationClass C D
          (CoordinateModule.cubicUnit C D
            (WeakTriple.mk i i i le_rfl le_rfl)) := by
      rw [hd']
      change expectedWord C D [.x i, .x i, .x i] = _
      exact expectedWord_cubic C D i i i le_rfl le_rfl
    rw [show C.d i - 2 = 0 by omega, hword, hc2, hc3]
    simp only [lt_self_iff_false, Nat.not_lt_zero, if_false, zero_smul,
      one_smul, sub_zero, add_zero, neg_smul]
    abel
  · rcases eq_or_lt_of_le (show 3 ≤ C.d i by omega) with hd3 | hd3
    · have hd' : C.d i = 3 := by omega
      have hc2 : binomZ (C.d i) 2 = 3 := by simp [hd', binomZ]
      have hc3 : binomZ (C.d i) 3 = 1 := by simp [hd', binomZ]
      have hword : expectedWord C D
          ([.x i] ++ List.replicate (C.d i) (.x i)) =
          relationClass C D
            (CoordinateModule.quarticUnit C D
              (WeakQuadruple.iiij i i (WeakPair.ii i).2)) := by
        rw [hd']
        change expectedWord C D [.x i, .x i, .x i, .x i] = _
        convert expectedWord_quartic C D i i i i le_rfl le_rfl le_rfl
      rw [show C.d i - 2 = 1 by omega, hword, hc2, hc3]
      simp only [Nat.zero_lt_succ, if_true, lt_self_iff_false, if_false,
        one_smul, neg_smul, add_zero]
      abel
    · have hd4 : 4 ≤ C.d i := by omega
      have hword : expectedWord C D
          ([.x i] ++ List.replicate (C.d i) (.x i)) = 0 := by
        apply expectedWord_eq_zero_of_weight_ge_five C D
        simp [Certificate.weight, collectionLetterWeight]
        omega
      rw [hword, add_zero]
      simp only [show 0 < C.d i - 2 by omega,
        show 1 < C.d i - 2 by omega, if_pos, neg_smul, smul_add]
      abel

theorem allWords_splitPowerReplacement_ordered_z
    (hclass : gamma G 5 = ⊥) (l : Fin C.r) :
    Certificate.AllWords OrderedWord
      (splitPowerReplacement C D (.z l)) := by
  rw [splitPowerReplacement, Certificate.allWords_append]
  constructor
  · rw [Certificate.allWords_append]
    constructor
    · rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
      apply allWords_deltaProductCert_ordered C D
      exact collectionWord_ordered C D _
    · intro term hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      simp [OrderedWord]
  · rw [Certificate.allWords_scale]
    intro term hterm
    simp only [nonlinearLowerBinomialCert, List.mem_map] at hterm
    rcases hterm with ⟨k, _hk, rfl⟩
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)

theorem minWeight_splitPowerReplacement_z
    (hclass : gamma G 5 = ⊥) (l : Fin C.r) :
    Certificate.MinWeight (collectionLetterWeight C D) 3
      (splitPowerReplacement C D (.z l)) := by
  rw [splitPowerReplacement]
  change Certificate.AllWords (fun word =>
    3 ≤ Certificate.weight (collectionLetterWeight C D) word) _
  rw [Certificate.allWords_append]
  constructor
  · rw [Certificate.allWords_append]
    constructor
    · intro term hterm
      have h := minWeight_higherPowerCert C D hclass (.z l) term hterm
      simp [collectionLetterWeight] at h ⊢
      omega
    · intro term hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      simp [Certificate.weight, collectionLetterWeight]
  · rw [Certificate.allWords_scale]
    intro term hterm
    have h := minWeight_nonlinearLowerBinomialCert
      (collectionLetterWeight C D) (.z l)
      (collectionLetterModulus C D (.z l)) term hterm
    have h' : 6 ≤ Certificate.weight
        (collectionLetterWeight C D) term.2 := by
      simpa [collectionLetterWeight] using h
    omega

theorem allWords_splitPowerReplacement_shape
    (hclass : gamma G 5 = ⊥) (selected : CollectionLetter C D) :
    Certificate.AllWords (PowerReplacementShape C D selected)
      (splitPowerReplacement C D selected) := by
  rw [splitPowerReplacement, Certificate.allWords_append]
  constructor
  · rw [Certificate.allWords_append]
    constructor
    · intro term hterm
      exact Or.inl (higherPowerCert_later C D hclass selected term hterm)
    · intro term hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      exact Or.inr ⟨1, by omega,
        collectionLetterModulus_ge_two C D selected, by simp⟩
  · rw [Certificate.allWords_scale]
    intro term hterm
    simp only [nonlinearLowerBinomialCert, List.mem_map] at hterm
    rcases hterm with ⟨k, hk, rfl⟩
    refine Or.inr ⟨k + 2, by omega, ?_, rfl⟩
    have hk' := Finset.mem_range.mp (Finset.mem_toList.mp hk)
    omega

theorem powerReplacementShape_exponent_lt_replicate
    (selected : CollectionLetter C D)
    (word : List (CollectionLetter C D))
    (hshape : PowerReplacementShape C D selected word) :
    CollectionExponentLT C D (wordExponent C D word)
      (wordExponent C D
        (List.replicate (collectionLetterModulus C D selected) selected)) := by
  apply collectionExponentLT_of_first_changed C D selected
  · intro l hls
    have hwordZero : word.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (powerReplacementShape_atLeast C D hshape l hl)) hls
    have hne : selected ≠ l := ne_of_gt hls
    simp [wordExponent, hwordZero, List.count_replicate, hne]
  · have hcount := powerReplacementShape_count_lt C D hshape
    simpa [wordExponent] using hcount

/-- Adding the same strictly earlier prefix to a shaped replacement keeps
the first changed exponent at the selected letter. -/
theorem context_powerReplacementShape_exponent_lt
    (selected : CollectionLetter C D)
    (before word : List (CollectionLetter C D))
    (hbefore : EarlierThan C D selected before)
    (hshape : PowerReplacementShape C D selected word) :
    CollectionExponentLT C D (wordExponent C D (before ++ word))
      (wordExponent C D
        (before ++ List.replicate
          (collectionLetterModulus C D selected) selected)) := by
  apply collectionExponentLT_of_first_changed C D selected
  · intro l hls
    have hwordZero : word.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (powerReplacementShape_atLeast C D hshape l hl)) hls
    have hne : selected ≠ l := ne_of_gt hls
    simp [wordExponent, List.count_append, hwordZero,
      List.count_replicate, hne]
  · have hbeforeZero : before.count selected = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (lt_irrefl selected) (hbefore selected hl)
    have hcount := powerReplacementShape_count_lt C D hshape
    simp only [wordExponent, List.count_append, hbeforeZero,
      List.count_replicate_self, zero_add]
    exact hcount

/-- The uncollected split replacement is ordered whenever its higher-power
normal word is used without a later suffix. -/
theorem allWords_splitPowerReplacement_ordered
    (hclass : gamma G 5 = ⊥) (selected : CollectionLetter C D) :
    Certificate.AllWords OrderedWord
      (splitPowerReplacement C D selected) := by
  rw [splitPowerReplacement, Certificate.allWords_append]
  constructor
  · rw [Certificate.allWords_append]
    constructor
    · rw [higherPowerCert]
      split_ifs with hw
      · apply allWords_deltaProductCert_ordered C D
        exact collectionWord_ordered C D _
      · simp [Certificate.AllWords]
    · intro term hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      simp [OrderedWord]
  · rw [Certificate.allWords_scale]
    intro term hterm
    simp only [nonlinearLowerBinomialCert, List.mem_map] at hterm
    rcases hterm with ⟨k, _hk, rfl⟩
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)

/-- The split replacement has at least the weight of its selected linear
term. -/
theorem minWeight_splitPowerReplacement
    (hclass : gamma G 5 = ⊥) (selected : CollectionLetter C D) :
    Certificate.MinWeight (collectionLetterWeight C D)
      (collectionLetterWeight C D selected)
      (splitPowerReplacement C D selected) := by
  rw [splitPowerReplacement]
  change Certificate.AllWords (fun word =>
    collectionLetterWeight C D selected ≤
      Certificate.weight (collectionLetterWeight C D) word) _
  rw [Certificate.allWords_append]
  constructor
  · rw [Certificate.allWords_append]
    constructor
    · intro term hterm
      have h := minWeight_higherPowerCert C D hclass selected term hterm
      omega
    · intro term hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      simp [Certificate.weight]
  · rw [Certificate.allWords_scale]
    intro term hterm
    have h := minWeight_nonlinearLowerBinomialCert
      (collectionLetterWeight C D) selected
      (collectionLetterModulus C D selected) term hterm
    have hp := collectionLetterWeight_pos C D selected
    omega

/-- Prefixing a split replacement by strictly earlier letters preserves
orderedness. -/
theorem allWords_context_splitPowerReplacement_ordered
    (hclass : gamma G 5 = ⊥) (selected : CollectionLetter C D)
    (before : List (CollectionLetter C D))
    (hbeforeOrdered : OrderedWord before)
    (hbefore : EarlierThan C D selected before) :
    Certificate.AllWords OrderedWord
      (Certificate.context before []
        (splitPowerReplacement C D selected)) := by
  have hordered := allWords_splitPowerReplacement_ordered C D hclass selected
  have hshape := allWords_splitPowerReplacement_shape C D hclass selected
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [List.append_nil]
  change (before ++ source.2).Pairwise (fun a b => a ≤ b)
  rw [List.pairwise_append]
  refine ⟨hbeforeOrdered, hordered source hsource, ?_⟩
  intro a ha b hb
  exact (hbefore a ha).le.trans
    (powerReplacementShape_atLeast C D (hshape source hsource) b hb)

theorem allWords_nonlinearPowerReplacement_ordered
    (hclass : gamma G 5 = ⊥) (selected : CollectionLetter C D) :
    Certificate.AllWords OrderedWord
      (nonlinearPowerReplacement C D selected) := by
  rw [nonlinearPowerReplacement, Certificate.allWords_append]
  constructor
  · rw [higherPowerCert]
    split_ifs with hw
    · apply allWords_deltaProductCert_ordered C D
      exact collectionWord_ordered C D _
    · simp [Certificate.AllWords]
  · rw [Certificate.allWords_scale]
    intro term hterm
    simp only [nonlinearLowerBinomialCert, List.mem_map] at hterm
    rcases hterm with ⟨k, _hk, rfl⟩
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)

theorem allWords_context_nonlinearPowerReplacement_ordered
    (hclass : gamma G 5 = ⊥) (selected : CollectionLetter C D)
    (before : List (CollectionLetter C D))
    (hbeforeOrdered : OrderedWord before)
    (hbefore : EarlierThan C D selected before) :
    Certificate.AllWords OrderedWord
      (Certificate.context before []
        (nonlinearPowerReplacement C D selected)) := by
  have hordered :=
    allWords_nonlinearPowerReplacement_ordered C D hclass selected
  have hshape :=
    allWords_nonlinearPowerReplacement_shape C D hclass selected
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [List.append_nil]
  change (before ++ source.2).Pairwise (fun a b => a ≤ b)
  rw [List.pairwise_append]
  refine ⟨hbeforeOrdered, hordered source hsource, ?_⟩
  intro a ha b hb
  exact (hbefore a ha).le.trans
    (powerReplacementShape_atLeast C D (hshape source hsource) b hb)

/-- A certificate supported strictly below the current exponent can be
evaluated term by term with the explicit induction hypothesis. -/
theorem psi_certificateI3_eq_expectedCertificate
    (hclass : gamma G 5 = ⊥)
    (exponent : CollectionLetter C D → ℕ)
    (ih : PsiInductionHypothesis C D hclass exponent)
    (cert : Certificate.Cert (CollectionLetter C D))
    (hordered : Certificate.AllWords OrderedWord cert)
    (hweight : Certificate.MinWeight (collectionLetterWeight C D) 3 cert)
    (hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word) exponent) cert) :
    psi C D hclass (certificateI3 C D cert hweight) =
      expectedCertificate C D cert := by
  induction cert with
  | nil =>
      have harg : certificateI3 C D [] (fun term hterm => by simp at hterm) = 0 := by
        apply Subtype.ext
        simp [certificateI3, Certificate.eval]
      rw [harg, map_zero]
      rfl
  | cons term tail ihtail =>
      have hterm : term ∈ term :: tail := by simp
      have hword3 := hweight term hterm
      have htailOrdered : Certificate.AllWords OrderedWord tail := by
        intro source hsource
        exact hordered source (by simp [hsource])
      have htailWeight :
          Certificate.MinWeight (collectionLetterWeight C D) 3 tail := by
        intro source hsource
        exact hweight source (by simp [hsource])
      have htailSmaller : Certificate.AllWords (fun word =>
          CollectionExponentLT C D (wordExponent C D word) exponent) tail := by
        intro source hsource
        exact hsmaller source (by simp [hsource])
      have harg :
          certificateI3 C D (term :: tail) hweight =
            term.1 • orderedWordI3 C D term.2 hword3 +
              certificateI3 C D tail htailWeight := by
        apply Subtype.ext
        simp [certificateI3, orderedWordI3, Certificate.eval]
      rw [harg, map_add, map_zsmul,
        ih term.2 (hordered term hterm) (hsmaller term hterm) hword3,
        ihtail htailOrdered htailWeight htailSmaller]
      rfl

/-- H2.  A certificate supported on ordered words of weight at least five
and strictly below the current exponent is sent to zero by `psi`. -/
theorem psi_certificateI3_eq_zero (hclass : gamma G 5 = ⊥)
    (exponent : CollectionLetter C D → ℕ)
    (ih : PsiInductionHypothesis C D hclass exponent)
    (cert : Certificate.Cert (CollectionLetter C D))
    (hordered : Certificate.AllWords OrderedWord cert)
    (hweight : Certificate.MinWeight (collectionLetterWeight C D) 5 cert)
    (hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word) exponent) cert) :
    psi C D hclass (certificateI3 C D cert (fun term hterm => by
      exact le_trans (by omega : 3 ≤ 5) (hweight term hterm))) = 0 := by
  induction cert with
  | nil =>
      have harg : certificateI3 C D [] (fun term hterm => by simp at hterm) = 0 := by
        apply Subtype.ext
        simp [certificateI3, Certificate.eval]
      rw [harg, map_zero]
  | cons term tail ihtail =>
      have hterm : term ∈ term :: tail := by simp
      have hword5 := hweight term hterm
      have hword3 : 3 ≤ Certificate.weight
          (collectionLetterWeight C D) term.2 := le_trans (by omega) hword5
      have htailOrdered : Certificate.AllWords OrderedWord tail := by
        intro source hsource
        exact hordered source (by simp [hsource])
      have htailWeight :
          Certificate.MinWeight (collectionLetterWeight C D) 5 tail := by
        intro source hsource
        exact hweight source (by simp [hsource])
      have htailSmaller : Certificate.AllWords (fun word =>
          CollectionExponentLT C D (wordExponent C D word) exponent) tail := by
        intro source hsource
        exact hsmaller source (by simp [hsource])
      have harg :
          certificateI3 C D (term :: tail) (fun source hsource => by
            exact le_trans (by omega : 3 ≤ 5) (hweight source hsource)) =
            term.1 • orderedWordI3 C D term.2 hword3 +
              certificateI3 C D tail (fun source hsource => by
                exact le_trans (by omega : 3 ≤ 5)
                  (htailWeight source hsource)) := by
        apply Subtype.ext
        simp [certificateI3, orderedWordI3, Certificate.eval]
      rw [harg, map_add, map_zsmul]
      have hhead := ih term.2 (hordered term hterm)
        (hsmaller term hterm) hword3
      rw [hhead, expectedWord_eq_zero_of_weight_ge_five C D term.2 hword5,
        smul_zero]
      simpa using ihtail htailOrdered htailWeight htailSmaller

/-- H5.  In a full-power reduction whose outside-plus-selected boundary is
already at least five, every reduced term is a strictly smaller high-weight
word, so the current word evaluates to zero. -/
theorem psi_contextualFullPower_of_boundary_five
    (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    (before suffix : List (CollectionLetter C D))
    (hbeforeOrdered : OrderedWord before)
    (hbefore : EarlierThan C D selected before)
    (hsuffix : AtLeast selected suffix)
    (hboundary : 5 ≤
      Certificate.weight (collectionLetterWeight C D) before +
        collectionLetterWeight C D selected +
        Certificate.weight (collectionLetterWeight C D) suffix)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D
        (before ++ List.replicate
          (collectionLetterModulus C D selected) selected ++ suffix))) :
    let word := before ++ List.replicate
      (collectionLetterModulus C D selected) selected ++ suffix
    ∀ hweight : 3 ≤
        Certificate.weight (collectionLetterWeight C D) word,
      psi C D hclass (orderedWordI3 C D word hweight) =
        expectedWord C D word := by
  intro word hword3
  obtain ⟨cert, heval, hcertOrdered, hcertWeight, hcertSmaller⟩ :=
    exists_contextualPowerReduction C D hclass selected before suffix
      hbeforeOrdered hbefore hsuffix
  have hcertFive :
      Certificate.MinWeight (collectionLetterWeight C D) 5 cert := by
    intro term hterm
    exact le_trans hboundary (hcertWeight term hterm)
  have hcertThree :
      Certificate.MinWeight (collectionLetterWeight C D) 3 cert := by
    intro term hterm
    exact le_trans (by omega : 3 ≤ 5) (hcertFive term hterm)
  have harg :
      orderedWordI3 C D word hword3 =
        certificateI3 C D cert hcertThree := by
    apply Subtype.ext
    rw [coe_orderedWordI3, coe_certificateI3]
    exact heval.symm
  rw [harg]
  have hzero := psi_certificateI3_eq_zero C D hclass
    (wordExponent C D word) ih cert hcertOrdered hcertFive hcertSmaller
  have hword5 : 5 ≤
      Certificate.weight (collectionLetterWeight C D) word := by
    have hm := collectionLetterModulus_ge_two C D selected
    rw [show Certificate.weight (collectionLetterWeight C D) word =
        Certificate.weight (collectionLetterWeight C D) before +
          (collectionLetterModulus C D selected *
            collectionLetterWeight C D selected +
          Certificate.weight (collectionLetterWeight C D) suffix) by
      simp [word, Certificate.weight]]
    have hmul : collectionLetterWeight C D selected ≤
        collectionLetterModulus C D selected *
          collectionLetterWeight C D selected :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [hzero, expectedWord_eq_zero_of_weight_ge_five C D word hword5]

/-- Replacing a complete selected block by one selected letter strictly
decreases the lexicographic exponent while preserving every earlier count. -/
theorem linearContext_exponent_lt_fullPower
    (selected : CollectionLetter C D)
    (before suffix : List (CollectionLetter C D))
    (hbefore : EarlierThan C D selected before)
    (hsuffix : AtLeast selected suffix) :
    CollectionExponentLT C D
      (wordExponent C D (before ++ [selected] ++ suffix))
      (wordExponent C D
        (before ++ List.replicate
          (collectionLetterModulus C D selected) selected ++ suffix)) := by
  apply collectionExponentLT_of_first_changed C D selected
  · intro l hls
    have hsuffixZero : suffix.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (hsuffix l hl)) hls
    have hne : selected ≠ l := ne_of_gt hls
    simp [wordExponent, List.count_append, hsuffixZero,
      List.count_replicate, hne]
  · have hbeforeZero : before.count selected = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (lt_irrefl selected) (hbefore selected hl)
    have hm := collectionLetterModulus_ge_two C D selected
    simp [wordExponent, List.count_append, hbeforeZero]
    omega

/-- H7.  At boundary four the nonlinear replacement is already of weight
five.  Its linear term is killed by the appropriate cyclic coordinate
modulus (H6), leaving zero for the original full-power word. -/
theorem psi_contextualFullPower_of_boundary_four
    (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    (before suffix : List (CollectionLetter C D))
    (hbeforeOrdered : OrderedWord before)
    (hbefore : EarlierThan C D selected before)
    (hsuffix : AtLeast selected suffix)
    (hlinearOrdered : OrderedWord (before ++ [selected] ++ suffix))
    (hboundary :
      Certificate.weight (collectionLetterWeight C D) before +
        collectionLetterWeight C D selected +
        Certificate.weight (collectionLetterWeight C D) suffix = 4)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D
        (before ++ List.replicate
          (collectionLetterModulus C D selected) selected ++ suffix))) :
    let word := before ++ List.replicate
      (collectionLetterModulus C D selected) selected ++ suffix
    ∀ hweight : 3 ≤
        Certificate.weight (collectionLetterWeight C D) word,
      psi C D hclass (orderedWordI3 C D word hweight) =
        expectedWord C D word := by
  intro word hword3
  let linearWord := before ++ [selected] ++ suffix
  have hlinearWeight : Certificate.weight (collectionLetterWeight C D)
      linearWord = 4 := by
    rw [show Certificate.weight (collectionLetterWeight C D) linearWord =
        Certificate.weight (collectionLetterWeight C D) before +
          (collectionLetterWeight C D selected +
            Certificate.weight (collectionLetterWeight C D) suffix) by
      simp [linearWord, Certificate.weight]]
    omega
  have hlinear3 : 3 ≤ Certificate.weight
      (collectionLetterWeight C D) linearWord := by omega
  have hlinearLT : CollectionExponentLT C D
      (wordExponent C D linearWord) (wordExponent C D word) := by
    dsimp only [linearWord, word]
    exact linearContext_exponent_lt_fullPower C D selected before suffix
      hbefore hsuffix
  have hlinearPsi := ih linearWord hlinearOrdered hlinearLT hlinear3
  have hlinearMem : selected ∈ linearWord := by
    dsimp only [linearWord]
    simp
  have hlinearKilled :
      (collectionLetterModulus C D selected : ℤ) •
        expectedWord C D linearWord = 0 :=
    modulus_smul_expectedWord_of_ordered_weight_four C D linearWord
      hlinearOrdered hlinearWeight selected hlinearMem
  obtain ⟨cert, heval, hcertOrdered, hcertWeight, hcertSmaller⟩ :=
    exists_contextualNonlinearPowerReduction C D hclass selected before suffix
      hbeforeOrdered hbefore hsuffix
  have hcertFive : Certificate.MinWeight
      (collectionLetterWeight C D) 5 cert := by
    intro term hterm
    have ht := hcertWeight term hterm
    omega
  have hcertThree : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    intro term hterm
    exact le_trans (by omega : 3 ≤ 5) (hcertFive term hterm)
  have hcertZero := psi_certificateI3_eq_zero C D hclass
    (wordExponent C D word) ih cert hcertOrdered hcertFive hcertSmaller
  have harg : certificateI3 C D cert hcertThree =
      orderedWordI3 C D word hword3 +
        (collectionLetterModulus C D selected : ℤ) •
          orderedWordI3 C D linearWord hlinear3 := by
    apply Subtype.ext
    rw [coe_certificateI3]
    change Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) cert = _
    rw [heval]
    rfl
  have hsum :
      psi C D hclass (orderedWordI3 C D word hword3) +
        (collectionLetterModulus C D selected : ℤ) •
          psi C D hclass (orderedWordI3 C D linearWord hlinear3) = 0 := by
    rw [← map_zsmul, ← map_add, ← harg]
    exact hcertZero
  rw [hlinearPsi, hlinearKilled, add_zero] at hsum
  have hword5 : 5 ≤ Certificate.weight
      (collectionLetterWeight C D) word := by
    have hm := collectionLetterModulus_ge_two C D selected
    have hw := collectionLetterWeight_pos C D selected
    dsimp only [word]
    rw [show Certificate.weight (collectionLetterWeight C D)
        (before ++ List.replicate
          (collectionLetterModulus C D selected) selected ++ suffix) =
        Certificate.weight (collectionLetterWeight C D) before +
          (collectionLetterModulus C D selected *
            collectionLetterWeight C D selected +
          Certificate.weight (collectionLetterWeight C D) suffix) by
      simp [Certificate.weight]]
    have hmul : collectionLetterWeight C D selected + 1 ≤
        collectionLetterModulus C D selected *
          collectionLetterWeight C D selected := by
      nlinarith
    omega
  rw [expectedWord_eq_zero_of_weight_ge_five C D word hword5]
  exact hsum

/-- H12.  A selected `Z_l` full power with no outside factor is cancelled
exactly by relation I. -/
theorem psi_zFull (hclass : gamma G 5 = ⊥) (l : Fin C.r)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D (List.replicate (C.f l) (.z l))))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      (List.replicate (C.f l) (.z l))) :
    psi C D hclass
        (orderedWordI3 C D (List.replicate (C.f l) (.z l)) hweight) =
      expectedWord C D (List.replicate (C.f l) (.z l)) := by
  let cert := splitPowerReplacement C D (.z l)
  have hordered := allWords_splitPowerReplacement_ordered_z C D hclass l
  have hcertWeight := minWeight_splitPowerReplacement_z C D hclass l
  have hshape := allWords_splitPowerReplacement_shape C D hclass (.z l)
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D (List.replicate (C.f l) (.z l)))) cert := by
    intro term hterm
    simpa [cert, collectionLetterModulus] using
      powerReplacementShape_exponent_lt_replicate C D (.z l) term.2
        (hshape term hterm)
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D (List.replicate (C.f l) (.z l))) ih cert
    hordered hcertWeight hsmaller
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D (List.replicate (C.f l) (.z l)) hweight := by
    apply Subtype.ext
    rw [coe_certificateI3, coe_orderedWordI3]
    dsimp only [cert]
    rw [eval_splitPowerReplacement C D hclass (.z l)]
    simp [collectionLetterValue, collectionLetterModulus,
      Certificate.evalWord]
  rw [harg] at hpsi
  rw [hpsi, expectedCertificate_splitPowerReplacement_z_eq_zero]
  apply Eq.symm
  apply expectedWord_eq_zero_of_weight_ge_five C D
  simp [Certificate.weight, collectionLetterWeight]
  have hf := C.f_ge_two l
  omega

/-- In the `X_i` context, every nonlinear lower binomial word for a
selected `Y_k` already has weight at least five. -/
theorem expectedCertificate_context_x_nonlinearLowerBinomial_y_eq_zero
    (i : Fin C.s) (k : Fin C.t) (m : ℕ) :
    expectedCertificate C D
        (Certificate.context [.x i] []
          (nonlinearLowerBinomialCert (.y k) m)) = 0 := by
  apply expectedCertificate_eq_zero_of_allWords C D
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [nonlinearLowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨n, _hn, rfl⟩
  apply expectedWord_eq_zero_of_weight_ge_five C D
  simp [Certificate.weight, collectionLetterWeight]
  omega

/-- The exact coordinate of the split `Y_k` full-power replacement in one
outside `X_i` context is the negative of relation IV, hence zero in the
presentation quotient. -/
theorem expectedCertificate_context_x_splitPowerReplacement_y_eq_zero
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) (k : Fin C.t) :
    expectedCertificate C D
        (Certificate.context [.x i] []
          (splitPowerReplacement C D (.y k))) = 0 := by
  rw [show Certificate.context [.x i] []
      (splitPowerReplacement C D (.y k)) =
        Certificate.context [.x i] [] (higherPowerCert C D (.y k)) ++
        Certificate.context [.x i] []
          [(-(collectionLetterModulus C D (.y k) : ℤ), [.y k])] ++
        Certificate.scale (-1)
          (Certificate.context [.x i] []
            (nonlinearLowerBinomialCert (.y k)
              (collectionLetterModulus C D (.y k)))) by
    simp [splitPowerReplacement, Certificate.context, Certificate.scale]]
  rw [expectedCertificate_append, expectedCertificate_append,
    expectedCertificate_scale]
  rw [expectedCertificate_context_x_higherPower_y C D hclass i k]
  have hlinear : expectedCertificate C D
      (Certificate.context [.x i] []
        [(-(collectionLetterModulus C D (.y k) : ℤ), [.y k])]) =
        (-(C.e k : ℤ)) • relationClass C D
          (CoordinateModule.mixedUnit C D i k) := by
    simp [Certificate.context, collectionLetterModulus]
  rw [hlinear]
  rw [expectedCertificate_context_x_nonlinearLowerBinomial_y_eq_zero,
    smul_zero, add_zero]
  have hrel : relationClass C D (relationIV C D i k) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relationSubmodule C D)).2
      (relationIV_mem_relationSubmodule C D i k)
  rw [relationIV, relationClass, map_sub, map_zsmul] at hrel
  rw [relationClass]
  calc
    (relationSubmodule C D).mkQ (DeltaXZ C D k i) +
          (-(C.e k : ℤ)) •
            (relationSubmodule C D).mkQ
              (CoordinateModule.mixedUnit C D i k) =
        -((C.e k : ℤ) •
            (relationSubmodule C D).mkQ
              (CoordinateModule.mixedUnit C D i k) -
          (relationSubmodule C D).mkQ (DeltaXZ C D k i)) := by
            simp only [neg_smul]
            abel
    _ = 0 := by rw [hrel, neg_zero]

/-- H11.  A complete `Y_k` power with one outside `X_i` factor is killed
exactly by relation IV. -/
theorem psi_yFull_with_x (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D ([.x i] ++ List.replicate (C.e k) (.y k))))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      ([.x i] ++ List.replicate (C.e k) (.y k))) :
    psi C D hclass
        (orderedWordI3 C D
          ([.x i] ++ List.replicate (C.e k) (.y k)) hweight) =
      expectedWord C D
        ([.x i] ++ List.replicate (C.e k) (.y k)) := by
  let cert := Certificate.context [.x i] []
    (splitPowerReplacement C D (.y k))
  have hbeforeOrdered : OrderedWord
      ([.x i] : List (CollectionLetter C D)) := by simp [OrderedWord]
  have hbefore : EarlierThan C D (.y k)
      ([.x i] : List (CollectionLetter C D)) := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst l
    apply collectionLetter_lt_of_weight_lt C D
    simp [collectionLetterWeight]
  have hordered : Certificate.AllWords OrderedWord cert := by
    dsimp only [cert]
    exact allWords_context_splitPowerReplacement_ordered C D hclass
      (.y k) [.x i] hbeforeOrdered hbefore
  have hbaseWeight := minWeight_splitPowerReplacement C D hclass (.y k)
  have hcertWeight : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    have hctx := Certificate.minWeight_context
      (collectionLetterWeight C D) [.x i] [] hbaseWeight
    simpa [cert, Certificate.weight, collectionLetterWeight] using hctx
  have hshape := allWords_splitPowerReplacement_shape C D hclass (.y k)
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          ([.x i] ++ List.replicate (C.e k) (.y k)))) cert := by
    intro term hterm
    simp only [cert, Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil]
    simpa [collectionLetterModulus] using
      context_powerReplacementShape_exponent_lt C D (.y k) [.x i]
        source.2 hbefore (hshape source hsource)
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D
      ([.x i] ++ List.replicate (C.e k) (.y k))) ih cert
      hordered hcertWeight hsmaller
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D
        ([.x i] ++ List.replicate (C.e k) (.y k)) hweight := by
    apply Subtype.ext
    rw [coe_certificateI3, coe_orderedWordI3]
    dsimp only [cert]
    rw [Certificate.eval_context, eval_splitPowerReplacement C D hclass]
    simp [collectionLetterValue, collectionLetterModulus,
      Certificate.evalWord]
  rw [harg] at hpsi
  rw [hpsi,
    expectedCertificate_context_x_splitPowerReplacement_y_eq_zero C D hclass]
  apply Eq.symm
  apply expectedWord_eq_zero_of_weight_ge_five C D
  simp [Certificate.weight, collectionLetterWeight]
  have he := C.e_ge_two k
  omega

/-- H14 together with H15--H17 for the last-power position.  The grouped
linear term is the integral scaled-quadratic basis vector. -/
theorem psi_xFull_after_x (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) (hij : i < j)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D ([.x i] ++ List.replicate (C.d j) (.x j))))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      ([.x i] ++ List.replicate (C.d j) (.x j))) :
    psi C D hclass
        (orderedWordI3 C D
          ([.x i] ++ List.replicate (C.d j) (.x j)) hweight) =
      expectedWord C D
        ([.x i] ++ List.replicate (C.d j) (.x j)) := by
  let cert := Certificate.context [.x i] []
    (nonlinearPowerReplacement C D (.x j))
  let p : OrderedXPair C := ⟨(i, j), hij.le⟩
  let basisIndex : I3GeneratorIndex C D :=
    Sum.inr (Sum.inr (Sum.inl p))
  have hbeforeOrdered : OrderedWord
      ([.x i] : List (CollectionLetter C D)) := by simp [OrderedWord]
  have hbefore : EarlierThan C D (.x j)
      ([.x i] : List (CollectionLetter C D)) := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst l
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val
    simpa using hij
  have hordered : Certificate.AllWords OrderedWord cert := by
    dsimp only [cert]
    exact allWords_context_nonlinearPowerReplacement_ordered C D hclass
      (.x j) [.x i] hbeforeOrdered hbefore
  have hbaseWeight :=
    minWeight_nonlinearPowerReplacement C D hclass (.x j)
  have hcertWeight : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    have hctx := Certificate.minWeight_context
      (collectionLetterWeight C D) [.x i] [] hbaseWeight
    simpa [cert, Certificate.weight, collectionLetterWeight] using hctx
  have hshape :=
    allWords_nonlinearPowerReplacement_shape C D hclass (.x j)
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          ([.x i] ++ List.replicate (C.d j) (.x j)))) cert := by
    intro term hterm
    simp only [cert, Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil]
    simpa [collectionLetterModulus] using
      context_powerReplacementShape_exponent_lt C D (.x j) [.x i]
        source.2 hbefore (hshape source hsource)
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D
      ([.x i] ++ List.replicate (C.d j) (.x j))) ih cert
      hordered hcertWeight hsmaller
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D
          ([.x i] ++ List.replicate (C.d j) (.x j)) hweight +
        (C.dRatio i j : ℤ) • i3Basis C D hclass basisIndex := by
    apply Subtype.ext
    rw [coe_certificateI3]
    change Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) cert =
      ((orderedWordI3 C D
          ([.x i] ++ List.replicate (C.d j) (.x j)) hweight :
          AugPow G 3) : ZG G) +
        (C.dRatio i j : ℤ) •
          (((i3Basis C D hclass basisIndex : AugPow G 3)) : ZG G)
    rw [coe_orderedWordI3]
    dsimp only [cert]
    rw [Certificate.eval_context,
      eval_nonlinearPowerReplacement C D hclass]
    simp only [Certificate.evalWord_nil, mul_one, collectionLetterValue,
      collectionLetterModulus, ]
    dsimp only [basisIndex, p]
    rw [coe_i3Basis]
    simp only [i3GeneratorValue, scaledQuadraticValue,
      Certificate.evalWord_append, Certificate.evalWord_cons,
      Certificate.evalWord_nil, mul_one]
    simp only [Certificate.evalWord, List.map_replicate,
      List.prod_replicate]
    rw [mul_add, mul_smul_comm, smul_smul]
    rw [show (C.dRatio i j : ℤ) * (C.d i : ℤ) = C.d j by
      have hn : C.dRatio i j * C.d i = C.d j := by
        simpa [Nat.mul_comm] using
          (d_mul_dRatio (C := C) (i := i) (j := j) hij.le)
      exact_mod_cast hn]
  rw [harg, map_add, map_zsmul,
    psi_scaledQuadratic C D hclass p,
    expectedCertificate_context_x_nonlinearPowerReplacement_x
      C D hclass i j hij] at hpsi
  calc
    psi C D hclass
        (orderedWordI3 C D
          ([.x i] ++ List.replicate (C.d j) (.x j)) hweight) =
      (psi C D hclass
          (orderedWordI3 C D
            ([.x i] ++ List.replicate (C.d j) (.x j)) hweight) +
        (C.dRatio i j : ℤ) • relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le))) -
        (C.dRatio i j : ℤ) • relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le)) := by abel
    _ = ((C.dRatio i j : ℤ) • relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le)) +
        expectedWord C D
          ([.x i] ++ List.replicate (C.d j) (.x j))) -
        (C.dRatio i j : ℤ) • relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le)) := by
            rw [hpsi]
    _ = expectedWord C D
          ([.x i] ++ List.replicate (C.d j) (.x j)) := by abel

/-- Diagonal weight-two boundary.  The fixed outside copy is itself the
selected letter, so the first-change count is `1+h < 1+d_i`. -/
theorem psi_xFull_after_same_x (hclass : gamma G 5 = ⊥)
    (i : Fin C.s)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D ([.x i] ++ List.replicate (C.d i) (.x i))))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      ([.x i] ++ List.replicate (C.d i) (.x i))) :
    psi C D hclass
        (orderedWordI3 C D
          ([.x i] ++ List.replicate (C.d i) (.x i)) hweight) =
      expectedWord C D
        ([.x i] ++ List.replicate (C.d i) (.x i)) := by
  let cert := Certificate.context [.x i] []
    (nonlinearPowerReplacement C D (.x i))
  let p : OrderedXPair C := diagonalOrderedXPair C i
  let basisIndex : I3GeneratorIndex C D :=
    Sum.inr (Sum.inr (Sum.inl p))
  have hsourceOrdered :=
    allWords_nonlinearPowerReplacement_ordered C D hclass (.x i)
  have hshape :=
    allWords_nonlinearPowerReplacement_shape C D hclass (.x i)
  have hordered : Certificate.AllWords OrderedWord cert := by
    intro term hterm
    simp only [cert, Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil]
    change (([BasicLetter.x i] ++ source.2).Pairwise (fun a b => a ≤ b))
    rw [List.pairwise_append]
    refine ⟨by simp, hsourceOrdered source hsource, ?_⟩
    intro a ha b hb
    have haeq : a = .x i := by simpa using ha
    subst a
    exact powerReplacementShape_atLeast C D (hshape source hsource) b hb
  have hbaseWeight :=
    minWeight_nonlinearPowerReplacement C D hclass (.x i)
  have hcertWeight : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    have hctx := Certificate.minWeight_context
      (collectionLetterWeight C D) [.x i] [] hbaseWeight
    simpa [cert, Certificate.weight, collectionLetterWeight] using hctx
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          ([.x i] ++ List.replicate (C.d i) (.x i)))) cert := by
    intro term hterm
    simp only [cert, Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil]
    apply collectionExponentLT_of_first_changed C D (.x i)
    · intro l hli
      have hsourceZero : source.2.count l = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (not_lt_of_ge
          (powerReplacementShape_atLeast C D
            (hshape source hsource) l hl)) hli
      have hne : (.x i : CollectionLetter C D) ≠ l := ne_of_gt hli
      simp [wordExponent, hsourceZero,
        List.count_replicate, hne]
    · have hcount :=
        powerReplacementShape_count_lt C D (hshape source hsource)
      simpa [wordExponent, List.count_append, collectionLetterModulus] using
        Nat.add_lt_add_left hcount 1
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D
      ([.x i] ++ List.replicate (C.d i) (.x i))) ih cert
      hordered hcertWeight hsmaller
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D
          ([.x i] ++ List.replicate (C.d i) (.x i)) hweight +
        i3Basis C D hclass basisIndex := by
    apply Subtype.ext
    rw [coe_certificateI3]
    change Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) cert =
      ((orderedWordI3 C D
          ([.x i] ++ List.replicate (C.d i) (.x i)) hweight :
          AugPow G 3) : ZG G) +
        (((i3Basis C D hclass basisIndex : AugPow G 3)) : ZG G)
    rw [coe_orderedWordI3]
    dsimp only [cert]
    rw [Certificate.eval_context,
      eval_nonlinearPowerReplacement C D hclass]
    simp only [Certificate.evalWord_nil, mul_one, collectionLetterValue,
      collectionLetterModulus]
    dsimp only [basisIndex, p, diagonalOrderedXPair]
    rw [coe_i3Basis]
    simp only [i3GeneratorValue, scaledQuadraticValue,
      
      Certificate.evalWord,
      ]
    rw [mul_add, mul_smul_comm]
    simp []
  rw [harg, map_add, psi_scaledQuadratic C D hclass p,
    expectedCertificate_context_x_nonlinearPowerReplacement_x_diag
      C D hclass i] at hpsi
  have hp : WeakPair.mk p.1.1 p.1.2 p.2 = WeakPair.ii i := by
    rfl
  rw [hp] at hpsi
  calc
    psi C D hclass
        (orderedWordI3 C D
          ([.x i] ++ List.replicate (C.d i) (.x i)) hweight) =
      (psi C D hclass
          (orderedWordI3 C D
            ([.x i] ++ List.replicate (C.d i) (.x i)) hweight) +
        relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.ii i))) -
        relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.ii i)) := by abel
    _ = (relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.ii i)) +
        expectedWord C D
          ([.x i] ++ List.replicate (C.d i) (.x i))) -
        relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.ii i)) := by
            rw [hpsi]
    _ = expectedWord C D
          ([.x i] ++ List.replicate (C.d i) (.x i)) := by abel

/-! ## Exact first-position commutator certificate

The remaining first-position power rows need the commutator correction before
the selected power can be moved past its right context.  We keep the
weight-three `Z` structure and the genuine weight-four remainder separate;
this makes both the weight-five error and its expected coordinate literal. -/

def commStructureCollectionWord (p : StrictPair C.s) :
    List (CollectionLetter C D) :=
  orderedPowerWord (BasicLetter.z : Fin C.r → CollectionLetter C D)
    (fun l => (C.alpha p.i p.j l).toNat)

noncomputable def commPowerCert (p : StrictPair C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  let structCert := deltaProductCert (commStructureCollectionWord C D p)
  let remainder := normalDifferenceCert C D (commPowerRemainder C p : G)
  structCert ++ remainder ++ Certificate.product structCert remainder

theorem eval_commStructureCollectionWord (p : StrictPair C.s) :
    ((commStructureCollectionWord C D p).map
      (collectionLetterValue C D)).prod = commStructureWord C p := by
  have hmap : (commStructureCollectionWord C D p).map
      (collectionLetterValue C D) =
      orderedPowerWord (fun l => C.z l)
        (fun l => (C.alpha p.i p.j l).toNat) := by
    unfold commStructureCollectionWord orderedPowerWord
    generalize (Finset.univ : Finset (Fin C.r)).sort
      (fun x y => x ≤ y) = indices
    induction indices with
    | nil => simp
    | cons head tail ih => simp [ih, collectionLetterValue]
  rw [hmap, prod_orderedPowerWord]
  unfold commStructureWord
  congr 1
  funext l
  rw [← zpow_natCast, Int.toNat_of_nonneg (C.alpha_nonneg p.i p.j l)]

theorem eval_commPowerCert (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Certificate.eval (fun l => delta G (collectionLetterValue C D l))
        (commPowerCert C D p) =
      delta G (commR (C.x p.i ^ C.d p.i) (C.x p.j)) := by
  let structCert := deltaProductCert (commStructureCollectionWord C D p)
  let remainder := normalDifferenceCert C D (commPowerRemainder C p : G)
  have hs : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l)) structCert =
      delta G (commStructureWord C p) := by
    dsimp only [structCert]
    rw [eval_deltaProductCert, eval_commStructureCollectionWord C D]
  have hr : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l)) remainder =
      delta G (commPowerRemainder C p : G) := by
    exact eval_normalDifferenceCert C D _
  rw [commPowerCert, Certificate.eval_append,
    Certificate.eval_append, Certificate.eval_product, hs, hr,
    ← delta_mul, comm_power_eq_structure_mul_remainder C hclass p]

theorem commStructureCollectionWord_ordered (p : StrictPair C.s) :
    OrderedWord (commStructureCollectionWord C D p) := by
  apply orderedPowerWord_pairwise
  intro i j hij
  change (BasicLetter.finEquiv C.s C.t C.r D.q (.z i)).val ≤
    (BasicLetter.finEquiv C.s C.t C.r D.q (.z j)).val
  simpa using hij

theorem commStructureCollectionWord_z
    (p : StrictPair C.s) {l : CollectionLetter C D}
    (hl : l ∈ commStructureCollectionWord C D p) :
    ∃ z : Fin C.r, l = .z z := by
  simp only [commStructureCollectionWord, orderedPowerWord] at hl
  rcases List.mem_flatMap.mp hl with ⟨z, _hz, hrep⟩
  exact ⟨z, List.eq_of_mem_replicate hrep⟩

theorem normalCollectionWord_commR_weight_ge_three (p : StrictPair C.s) :
    ∀ l ∈ normalCollectionWord C D
        (commPowerRemainder C p : G),
      4 ≤ collectionLetterWeight C D l :=
  normalCollectionWord_weight_ge C D (by omega) (by omega)
    (commPowerRemainder C p).2

theorem minWeight_commPowerCert (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 3
      (commPowerCert C D p) := by
  let structCert := deltaProductCert (commStructureCollectionWord C D p)
  let remainder := normalDifferenceCert C D (commPowerRemainder C p : G)
  have hs : Certificate.MinWeight (collectionLetterWeight C D) 3 structCert := by
    apply minWeight_deltaProductCert
    · omega
    · intro l hl
      obtain ⟨z, rfl⟩ := commStructureCollectionWord_z C D p hl
      simp [collectionLetterWeight]
  have hr : Certificate.MinWeight (collectionLetterWeight C D) 4 remainder := by
    dsimp only [remainder, normalDifferenceCert]
    apply minWeight_deltaProductCert
    · omega
    · exact normalCollectionWord_commR_weight_ge_three C D p
  change Certificate.AllWords (fun word => 3 ≤
    Certificate.weight (collectionLetterWeight C D) word)
      (structCert ++ remainder ++ Certificate.product structCert remainder)
  rw [Certificate.allWords_append, Certificate.allWords_append]
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · intro term hterm
    exact (hr term hterm).trans' (by omega)
  · have hp := Certificate.minWeight_product
      (collectionLetterWeight C D) hs hr
    intro term hterm
    exact (hp term hterm).trans' (by omega)

theorem allWords_commPowerCert_later (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Certificate.AllWords (LaterThan (.x p.i)) (commPowerCert C D p) := by
  let structCert := deltaProductCert (commStructureCollectionWord C D p)
  let remainder := normalDifferenceCert C D (commPowerRemainder C p : G)
  have hs : Certificate.AllWords (LaterThan (.x p.i)) structCert := by
    apply allWords_deltaProductCert_laterThan
    intro l hl
    obtain ⟨z, rfl⟩ := commStructureCollectionWord_z C D p hl
    apply collectionLetter_lt_of_weight_lt C D
    simp [collectionLetterWeight]
  have hr : Certificate.AllWords (LaterThan (.x p.i)) remainder := by
    dsimp only [remainder, normalDifferenceCert]
    apply allWords_deltaProductCert_laterThan
    intro l hl
    apply collectionLetter_lt_of_weight_lt C D
    have hw := normalCollectionWord_commR_weight_ge_three C D p l hl
    have hx : collectionLetterWeight C D (.x p.i) = 1 := by
      simp [collectionLetterWeight]
    rw [hx]
    omega
  change Certificate.AllWords (LaterThan (.x p.i))
    (structCert ++ remainder ++ Certificate.product structCert remainder)
  rw [Certificate.allWords_append, Certificate.allWords_append]
  refine ⟨⟨hs, hr⟩, ?_⟩
  intro term hterm l hl
  simp only [Certificate.product, List.mem_flatMap,
    List.mem_map] at hterm
  rcases hterm with ⟨left, hleft, right, hright, rfl⟩
  rcases List.mem_append.mp hl with hl | hl
  · exact hs left hleft l hl
  · exact hr right hright l hl

theorem allWords_commPowerCert_ordered (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Certificate.AllWords OrderedWord (commPowerCert C D p) := by
  let structCert := deltaProductCert (commStructureCollectionWord C D p)
  let remainder := normalDifferenceCert C D (commPowerRemainder C p : G)
  have hs : Certificate.AllWords OrderedWord structCert := by
    exact allWords_deltaProductCert_ordered C D _
      (commStructureCollectionWord_ordered C D p)
  have hr : Certificate.AllWords OrderedWord remainder := by
    dsimp only [remainder, normalDifferenceCert]
    exact allWords_deltaProductCert_ordered C D _
      (collectionWord_ordered C D _)
  change Certificate.AllWords OrderedWord
    (structCert ++ remainder ++ Certificate.product structCert remainder)
  rw [Certificate.allWords_append, Certificate.allWords_append]
  refine ⟨⟨hs, hr⟩, ?_⟩
  intro term hterm
  simp only [Certificate.product, List.mem_flatMap,
    List.mem_map] at hterm
  rcases hterm with ⟨left, hleft, right, hright, rfl⟩
  simp only []
  change (left.2 ++ right.2).Pairwise (fun a b => a ≤ b)
  rw [List.pairwise_append]
  refine ⟨hs left hleft, hr right hright, ?_⟩
  intro a ha b hb
  have hleftLetters := (allWords_deltaProductCert
    (word := commStructureCollectionWord C D p)
    (P := fun l => l ∈ commStructureCollectionWord C D p) (by simp))
    left hleft
  obtain ⟨z, rfl⟩ := commStructureCollectionWord_z C D p
    (hleftLetters.2 a ha)
  have hb4 : 4 ≤ collectionLetterWeight C D b := by
    have hrightLetters := (allWords_deltaProductCert
      (word := normalCollectionWord C D (commPowerRemainder C p : G))
      (P := fun l => l ∈ normalCollectionWord C D
        (commPowerRemainder C p : G)) (by simp)) right hright
    exact normalCollectionWord_commR_weight_ge_three C D p b
      (hrightLetters.2 b hb)
  apply (collectionLetter_lt_of_weight_lt C D ?_).le
  change 3 < collectionLetterWeight C D b
  omega

@[simp]
theorem expectedWord_z_long (l : Fin C.r)
    (head : CollectionLetter C D) (tail : List (CollectionLetter C D)) :
    expectedWord C D (.z l :: head :: tail) = 0 := by
  cases head <;> simp [expectedWord, wordCoordinate, relationClass]

theorem expectedCertificate_deltaProductCert_z
    (indices : List (Fin C.r)) :
    expectedCertificate C D
        (deltaProductCert
          (indices.map (BasicLetter.z : Fin C.r → CollectionLetter C D))) =
      relationClass C D
        ((indices.map fun l => CoordinateModule.freeZUnit C D l).sum) := by
  induction indices with
  | nil => simp [deltaProductCert, relationClass]
  | cons l tail ih =>
      have hproduct : expectedCertificate C D
          (Certificate.product [(1, [.z l])]
            (deltaProductCert
              (tail.map (BasicLetter.z :
                Fin C.r → CollectionLetter C D)))) = 0 := by
        apply expectedCertificate_eq_zero_of_allWords C D
        intro term hterm
        simp only [Certificate.product, List.mem_flatMap, List.mem_map] at hterm
        rcases hterm with ⟨left, hleft, right, hright, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hleft
        subst left
        rcases right with ⟨coefficient, rightWord⟩
        have hnonempty := (allWords_deltaProductCert
          (word := tail.map (BasicLetter.z :
            Fin C.r → CollectionLetter C D))
          (P := fun _ => True) (by simp))
            (coefficient, rightWord) hright |>.1
        cases rightWord with
        | nil => exact (hnonempty rfl).elim
        | cons head rest => simpa using expectedWord_z_long C D l head rest
      simp only [List.map_cons, deltaProductCert, expectedCertificate_append,
        expectedCertificate_cons, expectedCertificate_nil, one_smul,
        expectedWord_freeZ, ih, hproduct, add_zero, List.sum_cons]
      exact (map_add (relationSubmodule C D).mkQ _ _).symm

theorem commStructureCollectionWord_as_map (p : StrictPair C.s) :
    commStructureCollectionWord C D p =
      (orderedPowerWord (fun l : Fin C.r => l)
        (fun l => (C.alpha p.i p.j l).toNat)).map
          (BasicLetter.z : Fin C.r → CollectionLetter C D) := by
  unfold commStructureCollectionWord orderedPowerWord
  generalize (Finset.univ : Finset (Fin C.r)).sort
    (fun x y => x ≤ y) = indices
  induction indices with
  | nil => simp
  | cons head tail ih => simp [ih]

theorem expectedCertificate_commStructure (p : StrictPair C.s) :
    expectedCertificate C D
        (deltaProductCert (commStructureCollectionWord C D p)) =
      relationClass C D (alphaFreeZ C D p.i p.j) := by
  rw [commStructureCollectionWord_as_map,
    expectedCertificate_deltaProductCert_z]
  rw [sum_map_orderedPowerWord_nsmul]
  simp only [alphaFreeZ, relationClass, map_sum]
  apply Finset.sum_congr rfl
  intro l _hl
  rw [← natCast_zsmul, Int.toNat_of_nonneg (C.alpha_nonneg p.i p.j l)]

theorem expectedCertificate_context_x_commStructure
    (a : Fin C.s) (p : StrictPair C.s) :
    expectedCertificate C D
        (Certificate.context [.x a] []
          (deltaProductCert (commStructureCollectionWord C D p))) =
      relationClass C D (alphaXZ C D p.i p.j a) := by
  rw [expectedCertificate_context_x_deltaProduct_yzcentral C D a]
  · rw [commStructureCollectionWord_as_map]
    simp only [List.map_map]
    rw [sum_map_orderedPowerWord_nsmul]
    rw [alphaXZ, relationClass, map_sum]
    apply Finset.sum_congr rfl
    intro l _hl
    simp only [Function.comp_apply, xyOrZLetterClass]
    rw [← natCast_zsmul, Int.toNat_of_nonneg (C.alpha_nonneg p.i p.j l)]
    rw [relationClass, ← map_zsmul]
  · intro l hl
    obtain ⟨z, rfl⟩ := commStructureCollectionWord_z C D p hl
    exact Or.inr (Or.inl ⟨z, rfl⟩)

theorem expectedCertificate_context_x_normalDifference_gamma4_eq_zero
    (a : Fin C.s) (h : gamma G 4) :
    expectedCertificate C D
        (Certificate.context [.x a] []
          (normalDifferenceCert C D (h : G))) = 0 := by
  rw [normalDifferenceCert,
    expectedCertificate_context_x_deltaProduct_yzcentral C D a]
  · apply List.sum_eq_zero
    intro value hvalue
    rcases List.mem_map.mp hvalue with ⟨l, hl, rfl⟩
    have hw := normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
      (by omega : 4 ≤ 4) h.2 l hl
    cases l <;> simp_all [collectionLetterWeight, xyOrZLetterClass]
  · intro l hl
    have hw := normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
      (by omega : 4 ≤ 4) h.2 l hl
    cases l with
    | x i => simp [collectionLetterWeight] at hw
    | y k => simp [collectionLetterWeight] at hw
    | z z => simp [collectionLetterWeight] at hw
    | central m => exact Or.inr (Or.inr ⟨m, rfl⟩)

theorem expectedCertificate_commPowerCert (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    expectedCertificate C D (commPowerCert C D p) =
      relationClass C D
        (alphaFreeZ C D p.i p.j +
          CoordinateModule.centralElement C D (commPowerRemainder C p)) := by
  let structCert := deltaProductCert (commStructureCollectionWord C D p)
  let remainder := normalDifferenceCert C D (commPowerRemainder C p : G)
  have hs := expectedCertificate_commStructure C D p
  have hr := expectedCertificate_normalDifference_gamma4 C D
    (commPowerRemainder C p)
  have hp : expectedCertificate C D
      (Certificate.product structCert remainder) = 0 := by
    apply expectedCertificate_eq_zero_of_allWords C D
    intro term hterm
    apply expectedWord_eq_zero_of_weight_ge_five C D
    have hsw : Certificate.MinWeight (collectionLetterWeight C D) 3
        structCert := by
      apply minWeight_deltaProductCert
      · omega
      · intro l hl
        obtain ⟨z, rfl⟩ := commStructureCollectionWord_z C D p hl
        simp [collectionLetterWeight]
    have hrw : Certificate.MinWeight (collectionLetterWeight C D) 4
        remainder := by
      dsimp only [remainder, normalDifferenceCert]
      apply minWeight_deltaProductCert
      · omega
      · exact normalCollectionWord_commR_weight_ge_three C D p
    exact Certificate.minWeight_product
      (collectionLetterWeight C D) hsw hrw term hterm |>.trans' (by omega)
  change expectedCertificate C D
      (structCert ++ remainder ++ Certificate.product structCert remainder) = _
  rw [expectedCertificate_append, expectedCertificate_append, hs, hr, hp,
    add_zero]
  exact (map_add (relationSubmodule C D).mkQ _ _).symm

theorem expectedCertificate_context_x_commPowerCert
    (hclass : gamma G 5 = ⊥) (a : Fin C.s) (p : StrictPair C.s) :
    expectedCertificate C D
        (Certificate.context [.x a] [] (commPowerCert C D p)) =
      relationClass C D (alphaXZ C D p.i p.j a) := by
  let structCert := deltaProductCert (commStructureCollectionWord C D p)
  let remainder := normalDifferenceCert C D (commPowerRemainder C p : G)
  have hs := expectedCertificate_context_x_commStructure C D a p
  have hr := expectedCertificate_context_x_normalDifference_gamma4_eq_zero
    C D a (commPowerRemainder C p)
  have hp : expectedCertificate C D
      (Certificate.context [.x a] []
        (Certificate.product structCert remainder)) = 0 := by
    apply expectedCertificate_eq_zero_of_allWords C D
    intro term hterm
    apply expectedWord_eq_zero_of_weight_ge_five C D
    simp only [Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil, Certificate.weight_append]
    have hsw : Certificate.MinWeight (collectionLetterWeight C D) 3
        structCert := by
      apply minWeight_deltaProductCert
      · omega
      · intro l hl
        obtain ⟨z, rfl⟩ := commStructureCollectionWord_z C D p hl
        simp [collectionLetterWeight]
    have hrw : Certificate.MinWeight (collectionLetterWeight C D) 4
        remainder := by
      dsimp only [remainder, normalDifferenceCert]
      apply minWeight_deltaProductCert
      · omega
      · exact normalCollectionWord_commR_weight_ge_three C D p
    have hw := Certificate.minWeight_product
      (collectionLetterWeight C D) hsw hrw source hsource
    have htotal : 5 ≤ 1 +
        Certificate.weight (collectionLetterWeight C D) source.2 := by
      omega
    simpa [Certificate.weight, collectionLetterWeight] using htotal
  change expectedCertificate C D
      (Certificate.context [.x a] []
        (structCert ++ remainder ++ Certificate.product structCert remainder)) = _
  simp only [Certificate.context, List.map_append,
    expectedCertificate_append]
  rw [show structCert.map (fun term =>
      (term.1, [.x a] ++ term.2 ++ [])) =
      Certificate.context [.x a] [] structCert by rfl,
    show remainder.map (fun term =>
      (term.1, [.x a] ++ term.2 ++ [])) =
      Certificate.context [.x a] [] remainder by rfl,
    show (Certificate.product structCert remainder).map (fun term =>
      (term.1, [.x a] ++ term.2 ++ [])) =
      Certificate.context [.x a] []
        (Certificate.product structCert remainder) by rfl,
    hs, hr, hp]
  simp

/-- Quadratic and cubic terms of the nonlinear binomial tail when the fixed
outside `X` is on the right. -/
theorem expectedCertificate_nonlinearLowerBinomial_x_suffix
    (i j : Fin C.s) (hij : i ≤ j) (m : ℕ) :
    expectedCertificate C D
        (Certificate.context [] [.x j]
          (nonlinearLowerBinomialCert (.x i) m)) =
      (if 0 < m - 2 then
        binomZ m 2 • relationClass C D
          (CoordinateModule.cubicUnit C D
            (WeakTriple.mk i i j le_rfl hij)) else 0) +
      (if 1 < m - 2 then
        binomZ m 3 • relationClass C D
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.mk i i i j le_rfl le_rfl hij)) else 0) := by
  simp only [nonlinearLowerBinomialCert, Certificate.context, List.map_map,
    expectedCertificate]
  let f : ℕ → PresentationQuotient C D :=
    ((fun term : ℤ × List (CollectionLetter C D) =>
        term.1 • expectedWord C D term.2) ∘
      (fun term : ℤ × List (CollectionLetter C D) =>
        (term.1, [] ++ term.2 ++ [.x j])) ∘
      fun n => ((Nat.choose m (n + 2) : ℤ),
        List.replicate (n + 2) (.x i)))
  change (((Finset.range (m - 2)).toList.map f).sum) = _
  rw [Finset.sum_map_toList,
    sum_range_eq_first_two_of_tail_zero f (m - 2)]
  · have hf0 : f 0 = binomZ m 2 • relationClass C D
        (CoordinateModule.cubicUnit C D
          (WeakTriple.mk i i j le_rfl hij)) := by
      simp [f, binomZ, expectedWord_cubic, hij]
    have hf1 : f 1 = binomZ m 3 • relationClass C D
        (CoordinateModule.quarticUnit C D
          (WeakQuadruple.mk i i i j le_rfl le_rfl hij)) := by
      simp [f, binomZ, expectedWord_quartic, hij]
    rw [hf0, hf1]
  · intro n hn
    dsimp [f]
    rw [expectedWord_eq_zero_of_weight_ge_five C D, smul_zero]
    simp [Certificate.weight, collectionLetterWeight]
    omega

noncomputable def firstXDisplayedCert (p : StrictPair C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  Certificate.context [.x p.j] [] (higherPowerCert C D (.x p.i)) ++
    commPowerCert C D p ++
    Certificate.context [.x p.j] [] (commPowerCert C D p)

noncomputable def firstXErrorSource (p : StrictPair C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  let product := Certificate.product (higherPowerCert C D (.x p.i))
    (commPowerCert C D p)
  product ++ Certificate.context [.x p.j] [] product

theorem eval_firstXDisplayed_add_error (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Certificate.eval (fun l => delta G (collectionLetterValue C D l))
        (firstXDisplayedCert C D p ++ firstXErrorSource C D p) =
      delta G (C.x p.i ^ C.d p.i) * delta G (C.x p.j) := by
  let value : CollectionLetter C D → ZG G :=
    fun l => delta G (collectionLetterValue C D l)
  let A := delta G (C.x p.i ^ C.d p.i)
  let Xj := delta G (C.x p.j)
  let Q := delta G (commR (C.x p.i ^ C.d p.i) (C.x p.j))
  have hA : Certificate.eval value (higherPowerCert C D (.x p.i)) = A := by
    exact eval_higherPowerCert C D hclass _
  have hQ : Certificate.eval value (commPowerCert C D p) = Q := by
    exact eval_commPowerCert C D hclass p
  have hXj : Certificate.evalWord value [.x p.j] = Xj := by
    simp [value, Xj, collectionLetterValue]
  have hinterchange := delta_interchange
    (G := G) (C.x p.i ^ C.d p.i) (C.x p.j)
  change A * Xj = Xj * A + Q + A * Q + Xj * Q + Xj * A * Q at hinterchange
  change Certificate.eval value
      (firstXDisplayedCert C D p ++ firstXErrorSource C D p) = A * Xj
  simp only [firstXDisplayedCert, firstXErrorSource,
    Certificate.eval_append, Certificate.eval_context,
    Certificate.eval_product, Certificate.evalWord_nil, mul_one,
    hA, hQ, hXj]
  rw [hinterchange]
  noncomm_ring

theorem minWeight_firstXErrorSource (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 5
      (firstXErrorSource C D p) := by
  let product := Certificate.product (higherPowerCert C D (.x p.i))
    (commPowerCert C D p)
  have hA := minWeight_higherPowerCert C D hclass (.x p.i)
  have hQ := minWeight_commPowerCert C D hclass p
  have hp : Certificate.MinWeight (collectionLetterWeight C D) 5 product := by
    have h := Certificate.minWeight_product
      (collectionLetterWeight C D) hA hQ
    simpa [product, collectionLetterWeight] using h
  change Certificate.AllWords (fun word => 5 ≤
    Certificate.weight (collectionLetterWeight C D) word)
    (product ++ Certificate.context [.x p.j] [] product)
  rw [Certificate.allWords_append]
  refine ⟨hp, ?_⟩
  have hctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x p.j] [] hp
  intro term hterm
  have hw := hctx term hterm
  exact hw.trans' (by simp [Certificate.weight, collectionLetterWeight])

theorem allWords_firstXErrorSource_shape (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Certificate.AllWords (PowerReplacementShape C D (.x p.i))
      (firstXErrorSource C D p) := by
  let product := Certificate.product (higherPowerCert C D (.x p.i))
    (commPowerCert C D p)
  have hA := higherPowerCert_later C D hclass (.x p.i)
  have hQ := allWords_commPowerCert_later C D hclass p
  have hp : Certificate.AllWords (LaterThan (.x p.i)) product := by
    intro term hterm l hl
    simp only [product, Certificate.product, List.mem_flatMap,
      List.mem_map] at hterm
    rcases hterm with ⟨left, hleft, right, hright, rfl⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact hA left hleft l hl
    · exact hQ right hright l hl
  change Certificate.AllWords (PowerReplacementShape C D (.x p.i))
    (product ++ Certificate.context [.x p.j] [] product)
  rw [Certificate.allWords_append]
  constructor
  · intro term hterm
    exact Or.inl (hp term hterm)
  · intro term hterm
    simp only [Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil]
    apply Or.inl
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · have heq : l = .x p.j := by simpa using hl
      subst l
      change (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.i)).val <
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.j)).val
      simpa using p.2
    · exact hp source hsource l hl

theorem expectedCertificate_firstXDisplayedCert
    (hclass : gamma G 5 = ⊥) (p : StrictPair C.s) :
    expectedCertificate C D (firstXDisplayedCert C D p) =
      relationClass C D
        (Bmixed C D p.i p.j + Cxz C D p.i p.j +
          alphaFreeZ C D p.i p.j +
          CoordinateModule.centralElement C D (commPowerRemainder C p) +
          alphaXZ C D p.i p.j p.j) := by
  rw [firstXDisplayedCert, expectedCertificate_append,
    expectedCertificate_append,
    expectedCertificate_context_x_higherPower_x C D hclass p.j p.i,
    expectedCertificate_commPowerCert C D hclass p,
    expectedCertificate_context_x_commPowerCert C D hclass p.j p]
  simp only [relationClass, map_add]
  abel

theorem collectionExponentLT_trans
    {a b c : CollectionLetter C D → ℕ}
    (hab : CollectionExponentLT C D a b)
    (hbc : CollectionExponentLT C D b c) :
    CollectionExponentLT C D a c := by
  rcases hab with ⟨i, hi, hab⟩
  rcases hbc with ⟨j, hj, hbc⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ⟨i, fun k hki => (hi k hki).trans (hj k (hki.trans hij)),
      (hj i hij) ▸ hab⟩
  · subst j
    exact ⟨i, fun k hki => (hi k hki).trans (hj k hki), hab.trans hbc⟩
  · exact ⟨j, fun k hkj => (hi k (hkj.trans hij)).trans (hj k hkj),
      (hi j hij).symm ▸ hbc⟩

theorem allWords_higherPower_x_letters_weight_ge_two
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) :
    Certificate.AllWords (fun word => ∀ l ∈ word,
      2 ≤ collectionLetterWeight C D l) (higherPowerCert C D (.x i)) := by
  rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
  have hnormal := normalCollectionWord_weight_ge C D (by omega : 2 ≤ 2)
    (by omega : 2 ≤ 4) (collectionLetter_fullPower_mem_next C D (.x i))
  intro term hterm
  exact (allWords_deltaProductCert
    (word := normalCollectionWord C D (C.x i ^ C.d i))
    (P := fun l => 2 ≤ collectionLetterWeight C D l) hnormal)
      term hterm |>.2

theorem allWords_commPowerCert_letters_weight_ge_three
    (hclass : gamma G 5 = ⊥) (p : StrictPair C.s) :
    Certificate.AllWords (fun word => ∀ l ∈ word,
      3 ≤ collectionLetterWeight C D l) (commPowerCert C D p) := by
  let structCert := deltaProductCert (commStructureCollectionWord C D p)
  let remainder := normalDifferenceCert C D (commPowerRemainder C p : G)
  have hs : Certificate.AllWords (fun word => ∀ l ∈ word,
      3 ≤ collectionLetterWeight C D l) structCert := by
    intro term hterm
    have hletters := (allWords_deltaProductCert
      (word := commStructureCollectionWord C D p)
      (P := fun l => l ∈ commStructureCollectionWord C D p) (by simp))
        term hterm |>.2
    intro l hl
    obtain ⟨z, rfl⟩ := commStructureCollectionWord_z C D p (hletters l hl)
    simp [collectionLetterWeight]
  have hr : Certificate.AllWords (fun word => ∀ l ∈ word,
      3 ≤ collectionLetterWeight C D l) remainder := by
    dsimp only [remainder, normalDifferenceCert]
    intro term hterm
    have hletters := (allWords_deltaProductCert
      (word := normalCollectionWord C D (commPowerRemainder C p : G))
      (P := fun l => l ∈ normalCollectionWord C D
        (commPowerRemainder C p : G)) (by simp)) term hterm |>.2
    intro l hl
    exact (normalCollectionWord_commR_weight_ge_three C D p l
      (hletters l hl)).trans' (by omega)
  change Certificate.AllWords (fun word => ∀ l ∈ word,
      3 ≤ collectionLetterWeight C D l)
    (structCert ++ remainder ++ Certificate.product structCert remainder)
  rw [Certificate.allWords_append, Certificate.allWords_append]
  refine ⟨⟨hs, hr⟩, ?_⟩
  intro term hterm l hl
  simp only [Certificate.product, List.mem_flatMap,
    List.mem_map] at hterm
  rcases hterm with ⟨left, hleft, right, hright, rfl⟩
  rcases List.mem_append.mp hl with hl | hl
  · exact hs left hleft l hl
  · exact hr right hright l hl

theorem allWords_context_x_ordered_of_letters_weight_ge_two
    (a : Fin C.s) (cert : Certificate.Cert (CollectionLetter C D))
    (hordered : Certificate.AllWords OrderedWord cert)
    (hletters : Certificate.AllWords (fun word => ∀ l ∈ word,
      2 ≤ collectionLetterWeight C D l) cert) :
    Certificate.AllWords OrderedWord
      (Certificate.context [.x a] [] cert) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [List.append_nil]
  change (([BasicLetter.x a] ++ source.2).Pairwise (fun x y => x ≤ y))
  rw [List.pairwise_append]
  refine ⟨by simp, hordered source hsource, ?_⟩
  intro x hx y hy
  have hx' : x = .x a := by simpa using hx
  subst x
  apply (collectionLetter_lt_of_weight_lt C D ?_).le
  have hy2 := hletters source hsource y hy
  change 1 < collectionLetterWeight C D y
  omega

theorem allWords_firstXDisplayedCert_ordered
    (hclass : gamma G 5 = ⊥) (p : StrictPair C.s) :
    Certificate.AllWords OrderedWord (firstXDisplayedCert C D p) := by
  have hAord : Certificate.AllWords OrderedWord
      (higherPowerCert C D (.x p.i)) := by
    rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
    exact allWords_deltaProductCert_ordered C D _
      (collectionWord_ordered C D _)
  have hAw := allWords_higherPower_x_letters_weight_ge_two C D hclass p.i
  have hQord := allWords_commPowerCert_ordered C D hclass p
  have hQw3 := allWords_commPowerCert_letters_weight_ge_three C D hclass p
  have hQw2 : Certificate.AllWords (fun word => ∀ l ∈ word,
      2 ≤ collectionLetterWeight C D l) (commPowerCert C D p) := by
    intro term hterm l hl
    exact (hQw3 term hterm l hl).trans' (by omega)
  rw [firstXDisplayedCert, Certificate.allWords_append,
    Certificate.allWords_append]
  exact ⟨⟨allWords_context_x_ordered_of_letters_weight_ge_two C D p.j _
    hAord hAw, hQord⟩,
    allWords_context_x_ordered_of_letters_weight_ge_two C D p.j _
      hQord hQw2⟩

theorem minWeight_firstXDisplayedCert (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 3
      (firstXDisplayedCert C D p) := by
  have hA := minWeight_higherPowerCert C D hclass (.x p.i)
  have hActx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x p.j] [] hA
  have hQ := minWeight_commPowerCert C D hclass p
  have hQctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x p.j] [] hQ
  change Certificate.AllWords (fun word => 3 ≤
    Certificate.weight (collectionLetterWeight C D) word)
    (Certificate.context [.x p.j] [] (higherPowerCert C D (.x p.i)) ++
      commPowerCert C D p ++
      Certificate.context [.x p.j] [] (commPowerCert C D p))
  rw [Certificate.allWords_append, Certificate.allWords_append]
  refine ⟨⟨?_, hQ⟩, ?_⟩
  · intro term hterm
    have hw := hActx term hterm
    simpa [Certificate.weight, collectionLetterWeight] using hw
  · intro term hterm
    have hw := hQctx term hterm
    exact hw.trans' (by simp [Certificate.weight, collectionLetterWeight])

theorem allWords_firstXDisplayedCert_later
    (hclass : gamma G 5 = ⊥) (p : StrictPair C.s) :
    Certificate.AllWords (LaterThan (.x p.i))
      (firstXDisplayedCert C D p) := by
  have hA := higherPowerCert_later C D hclass (.x p.i)
  have hQ := allWords_commPowerCert_later C D hclass p
  have hxj : (.x p.i : CollectionLetter C D) < .x p.j := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.i)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.j)).val
    simpa using p.2
  rw [firstXDisplayedCert, Certificate.allWords_append,
    Certificate.allWords_append]
  refine ⟨⟨?_, hQ⟩, ?_⟩
  · intro term hterm l hl
    simp only [Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil] at hl
    rcases List.mem_append.mp hl with hl | hl
    · have heq : l = .x p.j := by simpa using hl
      subst l
      exact hxj
    · exact hA source hsource l hl
  · intro term hterm l hl
    simp only [Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil] at hl
    rcases List.mem_append.mp hl with hl | hl
    · have heq : l = .x p.j := by simpa using hl
      subst l
      exact hxj
    · exact hQ source hsource l hl

theorem allWords_firstXDisplayedCert_smaller
    (hclass : gamma G 5 = ⊥) (p : StrictPair C.s) :
    Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          (List.replicate (C.d p.i) (.x p.i) ++ [.x p.j])))
      (firstXDisplayedCert C D p) := by
  have hlater := allWords_firstXDisplayedCert_later C D hclass p
  have hxij : (.x p.i : CollectionLetter C D) < .x p.j := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.i)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.j)).val
    simpa using p.2
  intro term hterm
  apply collectionExponentLT_of_first_changed C D (.x p.i)
  · intro l hli
    have hsourceZero : term.2.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (hli.le)) (hlater term hterm l hl)
    have hnei : (.x p.i : CollectionLetter C D) ≠ l := ne_of_gt hli
    have hnej : (.x p.j : CollectionLetter C D) ≠ l :=
      ne_of_gt (hli.trans hxij)
    simp [wordExponent, List.count_append, List.count_replicate, hsourceZero,
      hnei, hnej]
  · have hsourceZero : term.2.count (.x p.i) = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (lt_irrefl (BasicLetter.x p.i : CollectionLetter C D))
        (hlater term hterm (.x p.i) hl)
    have hd := C.d_ge_two p.i
    simp only [wordExponent, List.count_append, hsourceZero,
      List.count_replicate_self, List.count_singleton]
    by_cases heq : p.j = p.i
    · exact (p.2.ne' heq).elim
    · simp [heq]
      omega

theorem exponent_replicate_x_lt_append_later_x (p : StrictPair C.s) :
    CollectionExponentLT C D
      (wordExponent C D (List.replicate (C.d p.i) (.x p.i)))
      (wordExponent C D
        (List.replicate (C.d p.i) (.x p.i) ++ [.x p.j])) := by
  have hxij : (.x p.i : CollectionLetter C D) < .x p.j := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.i)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.j)).val
    simpa using p.2
  apply collectionExponentLT_of_first_changed C D (.x p.j)
  · intro l hlj
    have hne : (.x p.j : CollectionLetter C D) ≠ l := ne_of_gt hlj
    simp [wordExponent, List.count_append, hne]
  · have hne : (.x p.i : CollectionLetter C D) ≠ .x p.j :=
      ne_of_lt hxij
    simp [wordExponent, List.count_append, ]

theorem allWords_firstXLower_ordered (p : StrictPair C.s) :
    Certificate.AllWords OrderedWord
      (Certificate.context ([] : List (CollectionLetter C D))
        [BasicLetter.x p.j]
        (nonlinearLowerBinomialCert
          (BasicLetter.x p.i : CollectionLetter C D) (C.d p.i))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [List.nil_append]
  simp only [nonlinearLowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨k, _hk, rfl⟩
  change (List.replicate (k + 2) (BasicLetter.x p.i) ++
    [BasicLetter.x p.j]).Pairwise (fun a b => a ≤ b)
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), by simp, ?_⟩
  intro a ha b hb
  have hai : a = (BasicLetter.x p.i : CollectionLetter C D) := by
    simpa using ha
  have hbj : b = (BasicLetter.x p.j : CollectionLetter C D) := by
    simpa using hb
  subst a
  subst b
  change (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.i)).val ≤
    (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.j)).val
  simpa using p.2.le

theorem minWeight_firstXLower (p : StrictPair C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 3
      (Certificate.context ([] : List (CollectionLetter C D))
        [BasicLetter.x p.j]
        (nonlinearLowerBinomialCert
          (BasicLetter.x p.i : CollectionLetter C D) (C.d p.i))) := by
  have hbase := minWeight_nonlinearLowerBinomialCert
    (collectionLetterWeight C D) (.x p.i) (C.d p.i)
  have hctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [] [.x p.j] hbase
  simpa [Certificate.weight, collectionLetterWeight] using hctx

theorem allWords_firstXLower_smaller (p : StrictPair C.s) :
    Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          (List.replicate (C.d p.i) (.x p.i) ++ [.x p.j])))
      (Certificate.context ([] : List (CollectionLetter C D))
        [BasicLetter.x p.j]
        (nonlinearLowerBinomialCert
          (BasicLetter.x p.i : CollectionLetter C D) (C.d p.i))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [List.nil_append]
  simp only [nonlinearLowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨k, hk, rfl⟩
  apply collectionExponentLT_of_first_changed C D (.x p.i)
  · intro l hli
    have hnei : (.x p.i : CollectionLetter C D) ≠ l := ne_of_gt hli
    have hxij : (.x p.i : CollectionLetter C D) < .x p.j := by
      change (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.i)).val <
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x p.j)).val
      simpa using p.2
    have hnej : (.x p.j : CollectionLetter C D) ≠ l :=
      ne_of_gt (hli.trans hxij)
    simp [wordExponent, List.count_append, List.count_replicate,
      hnei, 
      hnej]
  · have hk' := Finset.mem_range.mp (Finset.mem_toList.mp hk)
    simp only [wordExponent, List.count_append, List.count_replicate_self,
      List.count_singleton, ]
    omega

theorem expectedCertificate_firstXFullCert
    (hclass : gamma G 5 = ⊥) (p : StrictPair C.s)
    (error : Certificate.Cert (CollectionLetter C D))
    (herror : expectedCertificate C D error = 0) :
    expectedCertificate C D
        (firstXDisplayedCert C D p ++ error ++ Certificate.scale (-1)
          (Certificate.context [] [.x p.j]
            (nonlinearLowerBinomialCert (.x p.i) (C.d p.i)))) =
      relationClass C D
          (scaledQuadraticCoordinate C D
            (WeakPair.mk p.i p.j p.2.le)) +
        expectedWord C D
          (List.replicate (C.d p.i) (.x p.i) ++ [.x p.j]) := by
  rw [expectedCertificate_append, expectedCertificate_append,
    expectedCertificate_firstXDisplayedCert C D hclass p, herror,
    expectedCertificate_scale,
    expectedCertificate_nonlinearLowerBinomial_x_suffix
      C D p.i p.j p.2.le]
  simp only [add_zero]
  have hF : relationClass C D
      (scaledQuadraticCoordinate C D (WeakPair.mk p.i p.j p.2.le)) =
      -(binomZ (C.d p.i) 2 • relationClass C D
          (CoordinateModule.cubicUnit C D
            (WeakTriple.mk p.i p.i p.j le_rfl p.2.le))) -
        binomZ (C.d p.i) 3 • relationClass C D
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.mk p.i p.i p.i p.j le_rfl le_rfl p.2.le)) +
        relationClass C D
          (Bmixed C D p.i p.j + Cxz C D p.i p.j +
            alphaFreeZ C D p.i p.j +
            CoordinateModule.centralElement C D (commPowerRemainder C p) +
            alphaXZ C D p.i p.j p.j) := by
    simp only [relationClass, scaledQuadraticCoordinate, WeakPair.i,
      WeakPair.j, WeakPair.mk, WeakQuadruple.iiij, map_add, map_sub, map_neg,
      map_zsmul, neg_smul]
    split
    · rename_i h
      have hp : StrictPair.mk p.i p.j h = p := by
        apply Subtype.ext
        rfl
      rw [hp]
      simp only [map_add]
      abel
    · rename_i h
      exact (h p.2).elim
  rw [hF]
  have hd := C.d_ge_two p.i
  rcases eq_or_lt_of_le hd with hd2 | hd2
  · have hd' : C.d p.i = 2 := by omega
    have hc2 : binomZ (C.d p.i) 2 = 1 := by simp [hd', binomZ]
    have hc3 : binomZ (C.d p.i) 3 = 0 := by simp [hd', binomZ]
    have hword : expectedWord C D
        (List.replicate (C.d p.i) (.x p.i) ++ [.x p.j]) =
        relationClass C D (CoordinateModule.cubicUnit C D
          (WeakTriple.mk p.i p.i p.j le_rfl p.2.le)) := by
      simpa [hd'] using expectedWord_cubic C D p.i p.i p.j le_rfl p.2.le
    rw [show C.d p.i - 2 = 0 by omega, hword, hc2, hc3]
    simp only [lt_self_iff_false, Nat.not_lt_zero, if_false, zero_smul,
      one_smul, sub_zero, neg_smul]
    abel
  · rcases eq_or_lt_of_le (show 3 ≤ C.d p.i by omega) with hd3 | hd3
    · have hd' : C.d p.i = 3 := by omega
      have hc2 : binomZ (C.d p.i) 2 = 3 := by simp [hd', binomZ]
      have hc3 : binomZ (C.d p.i) 3 = 1 := by simp [hd', binomZ]
      have hword : expectedWord C D
          (List.replicate (C.d p.i) (.x p.i) ++ [.x p.j]) =
          relationClass C D (CoordinateModule.quarticUnit C D
            (WeakQuadruple.mk p.i p.i p.i p.j le_rfl le_rfl p.2.le)) := by
        simpa [hd'] using expectedWord_quartic C D
          p.i p.i p.i p.j le_rfl le_rfl p.2.le
      rw [show C.d p.i - 2 = 1 by omega, hword, hc2, hc3]
      simp only [Nat.zero_lt_succ, if_true, lt_self_iff_false, if_false,
        one_smul, neg_smul, add_zero]
      abel
    · have hd4 : 4 ≤ C.d p.i := by omega
      have hword : expectedWord C D
          (List.replicate (C.d p.i) (.x p.i) ++ [.x p.j]) = 0 := by
        apply expectedWord_eq_zero_of_weight_ge_five C D
        simp [Certificate.weight, collectionLetterWeight]
        omega
      rw [hword, add_zero]
      simp only [show 0 < C.d p.i - 2 by omega,
        show 1 < C.d p.i - 2 by omega, if_pos, neg_smul, smul_add]
      abel

/-- H13: a full `x_i`-power in the first position followed by a later
`x_j`.  The collected weight-five interchange error has zero expected
coordinate, while the remaining linear term is the retained integral
scaled-quadratic generator. -/
theorem psi_xFull_before_x (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) (hij : i < j)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D
        (List.replicate (C.d i) (.x i) ++ [.x j])))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      (List.replicate (C.d i) (.x i) ++ [.x j])) :
    psi C D hclass
        (orderedWordI3 C D
          (List.replicate (C.d i) (.x i) ++ [.x j]) hweight) =
      expectedWord C D
        (List.replicate (C.d i) (.x i) ++ [.x j]) := by
  let p : StrictPair C.s := StrictPair.mk i j hij
  have hsourceShape := allWords_firstXErrorSource_shape C D hclass p
  have hsourceWeight := minWeight_firstXErrorSource C D hclass p
  obtain ⟨error, herrorEval, herrorOrdered, herrorWeight,
      herrorSmallerBase⟩ :=
    exists_contextualCollectedReplacement C D hclass (.x p.i) [] []
      (by simp [OrderedWord])
      (by intro l hl; nomatch hl)
      (by intro l hl; nomatch hl)
      (firstXErrorSource C D p) 5 hsourceShape hsourceWeight
  have herrorEval' : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l)) error =
      Certificate.eval
        (fun l => delta G (collectionLetterValue C D l))
        (firstXErrorSource C D p) := by
    simpa using herrorEval
  have herrorWeight' : Certificate.MinWeight
      (collectionLetterWeight C D) 5 error := by
    simpa [Certificate.weight] using herrorWeight
  have herrorSmallerBase' : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D (List.replicate (C.d p.i) (.x p.i))))
      error := by
    simpa [collectionLetterModulus] using herrorSmallerBase
  have herrorExpected : expectedCertificate C D error = 0 := by
    apply expectedCertificate_eq_zero_of_allWords C D
    intro term hterm
    apply expectedWord_eq_zero_of_weight_ge_five C D
    exact herrorWeight' term hterm
  let lower := Certificate.context
    ([] : List (CollectionLetter C D)) [BasicLetter.x p.j]
      (nonlinearLowerBinomialCert
        (BasicLetter.x p.i : CollectionLetter C D) (C.d p.i))
  let cert := firstXDisplayedCert C D p ++ error ++
    Certificate.scale (-1) lower
  have hordered : Certificate.AllWords OrderedWord cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨allWords_firstXDisplayedCert_ordered C D hclass p,
      herrorOrdered⟩, by simpa [lower] using allWords_firstXLower_ordered C D p⟩
  have hcertWeight : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    dsimp only [cert]
    change Certificate.AllWords (fun word =>
      3 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (firstXDisplayedCert C D p ++ error ++
        Certificate.scale (-1) lower)
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    refine ⟨⟨minWeight_firstXDisplayedCert C D hclass p, ?_⟩, ?_⟩
    · intro term hterm
      exact (herrorWeight' term hterm).trans' (by omega)
    · simpa [lower] using minWeight_firstXLower C D p
  have hbaseTarget := exponent_replicate_x_lt_append_later_x C D p
  have herrorSmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          (List.replicate (C.d p.i) (.x p.i) ++ [.x p.j]))) error := by
    intro term hterm
    exact collectionExponentLT_trans C D
      (herrorSmallerBase' term hterm) hbaseTarget
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          (List.replicate (C.d p.i) (.x p.i) ++ [.x p.j]))) cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨allWords_firstXDisplayedCert_smaller C D hclass p,
      herrorSmaller⟩,
      by simpa [lower] using allWords_firstXLower_smaller C D p⟩
  let orderedPair : OrderedXPair C := ⟨(i, j), hij.le⟩
  let basisIndex : I3GeneratorIndex C D :=
    Sum.inr (Sum.inr (Sum.inl orderedPair))
  have hdisplayError : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l))
        (firstXDisplayedCert C D p ++ error) =
      delta G (C.x p.i ^ C.d p.i) * delta G (C.x p.j) := by
    rw [Certificate.eval_append, herrorEval',
      ← Certificate.eval_append]
    exact eval_firstXDisplayed_add_error C D hclass p
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D
          (List.replicate (C.d i) (.x i) ++ [.x j]) hweight +
        i3Basis C D hclass basisIndex := by
    apply Subtype.ext
    rw [coe_certificateI3]
    change Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) cert =
      ((orderedWordI3 C D
          (List.replicate (C.d i) (.x i) ++ [.x j]) hweight :
          AugPow G 3) : ZG G) +
        ((i3Basis C D hclass basisIndex : AugPow G 3) : ZG G)
    rw [coe_orderedWordI3]
    dsimp only [cert]
    rw [Certificate.eval_append, hdisplayError, Certificate.eval_scale]
    dsimp only [lower]
    rw [Certificate.eval_context, eval_nonlinearLowerBinomialCert]
    simp only [Certificate.evalWord_nil, one_mul,
      Certificate.evalWord_cons, mul_one, collectionLetterValue]
    dsimp only [basisIndex, orderedPair, p]
    rw [coe_i3Basis]
    simp only [i3GeneratorValue, scaledQuadraticValue,
      
      Certificate.evalWord,
      List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, StrictPair.mk,
      StrictPair.i, StrictPair.j]
    have hfull := delta_pow_eq_power_delta_sub_lower (C.x i)
      (by have hd := C.d_ge_two i; omega : 1 ≤ C.d i)
    rw [lowerBinomial_eq_linear_add_nonlinear
      (delta G (C.x i)) (C.d_ge_two i)] at hfull
    rw [hfull]
    simp only [sub_mul, add_mul, smul_mul_assoc, neg_smul]
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    noncomm_ring
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D
      (List.replicate (C.d i) (.x i) ++ [.x j])) ih cert
      hordered hcertWeight hsmaller
  rw [harg, map_add] at hpsi
  dsimp only [basisIndex] at hpsi
  rw [psi_scaledQuadratic C D hclass orderedPair] at hpsi
  have hpair : WeakPair.mk orderedPair.1.1 orderedPair.1.2 orderedPair.2 =
      WeakPair.mk i j hij.le := by rfl
  rw [hpair] at hpsi
  have hexpected : expectedCertificate C D cert =
      relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le)) +
        expectedWord C D
          (List.replicate (C.d i) (.x i) ++ [.x j]) := by
    simpa [cert, p] using
      expectedCertificate_firstXFullCert C D hclass p error herrorExpected
  rw [hexpected] at hpsi
  calc
    psi C D hclass
        (orderedWordI3 C D
          (List.replicate (C.d i) (.x i) ++ [.x j]) hweight) =
      (psi C D hclass
          (orderedWordI3 C D
            (List.replicate (C.d i) (.x i) ++ [.x j]) hweight) +
        relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le))) -
        relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le)) := by abel
    _ = (relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le)) +
        expectedWord C D
          (List.replicate (C.d i) (.x i) ++ [.x j])) -
        relationClass C D
          (scaledQuadraticCoordinate C D (WeakPair.mk i j hij.le)) := by
            rw [hpsi]
    _ = expectedWord C D
          (List.replicate (C.d i) (.x i) ++ [.x j]) := by abel

/-! ## The universal two-interchange certificate

This is the exact polynomial F6E.  Keeping it as certificate algebra avoids
expanding any normal-coordinate body prematurely. -/

def nonemptyUnitProductCert {Letter : Type*} :
    List (Certificate.Cert Letter) → Certificate.Cert Letter
  | [] => []
  | cert :: tail => cert ++ nonemptyUnitProductCert tail ++
      Certificate.product cert (nonemptyUnitProductCert tail)

theorem eval_nonemptyUnitProductCert {Letter R : Type*} [Ring R]
    (value : Letter → R) (certs : List (Certificate.Cert Letter)) :
    Certificate.eval value (nonemptyUnitProductCert certs) =
      (certs.map (fun cert => 1 + Certificate.eval value cert)).prod - 1 := by
  induction certs with
  | nil => simp [nonemptyUnitProductCert]
  | cons cert tail ih =>
      simp only [nonemptyUnitProductCert, Certificate.eval_append,
        Certificate.eval_product, List.map_cons, List.prod_cons, ih]
      noncomm_ring

theorem minWeight_nonemptyUnitProductCert {Letter : Type*}
    (letterWeight : Letter → ℕ)
    (certs : List (Certificate.Cert Letter))
    (hcerts : ∀ cert ∈ certs,
      Certificate.MinWeight letterWeight 1 cert) :
    Certificate.MinWeight letterWeight 1
      (nonemptyUnitProductCert certs) := by
  induction certs with
  | nil => simp [nonemptyUnitProductCert, Certificate.MinWeight,
      Certificate.AllWords]
  | cons cert tail ih =>
      have hhead := hcerts cert (by simp)
      have htail : ∀ source ∈ tail,
          Certificate.MinWeight letterWeight 1 source := by
        intro source hsource
        exact hcerts source (by simp [hsource])
      have hi := ih htail
      change Certificate.AllWords (fun word =>
        1 ≤ Certificate.weight letterWeight word)
        (cert ++ nonemptyUnitProductCert tail ++
          Certificate.product cert (nonemptyUnitProductCert tail))
      rw [Certificate.allWords_append, Certificate.allWords_append]
      refine ⟨⟨hhead, hi⟩, ?_⟩
      have hp := Certificate.minWeight_product letterWeight hhead hi
      intro term hterm
      exact (hp term hterm).trans' (by omega)

theorem allWords_product_letters {Letter : Type*} {P : Letter → Prop}
    {left right : Certificate.Cert Letter}
    (hleft : Certificate.AllWords (fun word => ∀ l ∈ word, P l) left)
    (hright : Certificate.AllWords (fun word => ∀ l ∈ word, P l) right) :
    Certificate.AllWords (fun word => ∀ l ∈ word, P l)
      (Certificate.product left right) := by
  intro term hterm l hl
  simp only [Certificate.product, List.mem_flatMap, List.mem_map] at hterm
  rcases hterm with ⟨a, ha, b, hb, rfl⟩
  rcases List.mem_append.mp hl with hl | hl
  · exact hleft a ha l hl
  · exact hright b hb l hl

theorem allWords_nonemptyUnitProductCert_letters {Letter : Type*}
    {P : Letter → Prop} (certs : List (Certificate.Cert Letter))
    (hcerts : ∀ cert ∈ certs,
      Certificate.AllWords (fun word => ∀ l ∈ word, P l) cert) :
    Certificate.AllWords (fun word => ∀ l ∈ word, P l)
      (nonemptyUnitProductCert certs) := by
  induction certs with
  | nil => simp [nonemptyUnitProductCert, Certificate.AllWords]
  | cons cert tail ih =>
      have hhead := hcerts cert (by simp)
      have htail : ∀ source ∈ tail,
          Certificate.AllWords (fun word => ∀ l ∈ word, P l) source := by
        intro source hsource
        exact hcerts source (by simp [hsource])
      have hi := ih htail
      rw [nonemptyUnitProductCert, Certificate.allWords_append,
        Certificate.allWords_append]
      exact ⟨⟨hhead, hi⟩, allWords_product_letters hhead hi⟩

noncomputable def twoInterchangeErrorCert
    (A : Certificate.Cert (CollectionLetter C D))
    (b c : CollectionLetter C D)
    (Q R T : Certificate.Cert (CollectionLetter C D)) :
    Certificate.Cert (CollectionLetter C D) :=
  let B : Certificate.Cert (CollectionLetter C D) := [(1, [b])]
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [c])]
  let middleR := K ++ A ++ Certificate.product K A
  let middleQ := B ++ A ++ Certificate.product B A
  Certificate.product B (Certificate.product middleR R) ++
    Certificate.product middleQ (Certificate.product K Q) ++
    Certificate.product (nonemptyUnitProductCert [B, A, K, Q]) T

theorem eval_twoInterchangeErrorCert
    (value : CollectionLetter C D → ZG G)
    (A : Certificate.Cert (CollectionLetter C D))
    (b c : CollectionLetter C D)
    (Q R T : Certificate.Cert (CollectionLetter C D)) :
    Certificate.eval value (twoInterchangeErrorCert C D A b c Q R T) =
      let Av := Certificate.eval value A
      let Bv := Certificate.evalWord value [b]
      let Cv := Certificate.evalWord value [c]
      let Qv := Certificate.eval value Q
      let Rv := Certificate.eval value R
      let Tv := Certificate.eval value T
      Bv * (Cv + Av + Cv * Av) * Rv +
        (Bv + Av + Bv * Av) * Cv * Qv +
        ((1 + Bv) * (1 + Av) * (1 + Cv) * (1 + Qv) - 1) * Tv := by
  simp only [twoInterchangeErrorCert, Certificate.eval_append,
    Certificate.eval_product, eval_nonemptyUnitProductCert,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Certificate.eval_cons, Certificate.eval_nil, one_smul, add_zero]
  noncomm_ring

theorem delta_two_interchange (a b c : G) :
    let A := delta G a
    let B := delta G b
    let Cc := delta G c
    let Q := delta G (commR a b)
    let R := delta G (commR a c)
    let T := delta G (commR (commR a b) c)
    A * B * Cc =
      B * Cc * A + B * R + Cc * Q + T +
        (B * (Cc + A + Cc * A) * R +
          (B + A + B * A) * Cc * Q +
          ((1 + B) * (1 + A) * (1 + Cc) * (1 + Q) - 1) * T) := by
  dsimp only
  let A := delta G a
  let B := delta G b
  let Cc := delta G c
  let Q := delta G (commR a b)
  let R := delta G (commR a c)
  let T := delta G (commR (commR a b) c)
  have hab : A * B = B * A + (1 + B) * (1 + A) * Q := by
    have h := delta_interchange (G := G) a b
    change A * B = B * A + Q + A * Q + B * Q + B * A * Q at h
    rw [h]
    noncomm_ring
  have hac : A * Cc = Cc * A + (1 + Cc) * (1 + A) * R := by
    have h := delta_interchange (G := G) a c
    change A * Cc = Cc * A + R + A * R + Cc * R + Cc * A * R at h
    rw [h]
    noncomm_ring
  have hqc : Q * Cc = Cc * Q + (1 + Cc) * (1 + Q) * T := by
    have h := delta_interchange (G := G) (commR a b) c
    change Q * Cc = Cc * Q + T + Q * T + Cc * T + Cc * Q * T at h
    rw [h]
    noncomm_ring
  have hR : B * (1 + Cc) * (1 + A) * R =
      B * R + B * (Cc + A + Cc * A) * R := by
    noncomm_ring
  have hQ : (1 + B) * (1 + A) * Cc * Q =
      Cc * Q + (B + A + B * A) * Cc * Q := by
    noncomm_ring
  have hT : (1 + B) * (1 + A) * (1 + Cc) * (1 + Q) * T =
      T + ((1 + B) * (1 + A) * (1 + Cc) * (1 + Q) - 1) * T := by
    noncomm_ring
  change A * B * Cc = _
  calc
    A * B * Cc = (B * A + (1 + B) * (1 + A) * Q) * Cc := by rw [hab]
    _ = B * (A * Cc) + (1 + B) * (1 + A) * (Q * Cc) := by
      noncomm_ring
    _ = B * (Cc * A + (1 + Cc) * (1 + A) * R) +
        (1 + B) * (1 + A) *
          (Cc * Q + (1 + Cc) * (1 + Q) * T) := by rw [hac, hqc]
    _ = B * Cc * A + B * (1 + Cc) * (1 + A) * R +
        (1 + B) * (1 + A) * Cc * Q +
        (1 + B) * (1 + A) * (1 + Cc) * (1 + Q) * T := by
      noncomm_ring
    _ = _ := by rw [hR, hQ, hT]; abel

/-- Collect every word of a certificate to the right of a fixed ordered
prefix.  This variant is useful for the explicit interchange errors: unlike
`exists_contextualCollectedReplacement`, it only assumes the two support
facts which are actually needed for the lexicographic decrease. -/
theorem exists_contextualCollectedCertificate_smaller
    (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    (before : List (CollectionLetter C D))
    (original : List (CollectionLetter C D))
    (source : Certificate.Cert (CollectionLetter C D)) (sourceWeight : ℕ)
    (hbeforeOrdered : OrderedWord before)
    (hbefore : EarlierThan C D selected before)
    (hsourceAtLeast : Certificate.AllWords (AtLeast selected) source)
    (hsourceCount : Certificate.AllWords (fun word =>
      word.count selected < original.count selected) source)
    (horiginalEarlier : ∀ l < selected,
      original.count l = before.count l)
    (hsourceWeight : Certificate.MinWeight (collectionLetterWeight C D)
      sourceWeight source) :
    ∃ cert : Certificate.Cert (CollectionLetter C D),
      Certificate.eval
          (fun l => delta G (collectionLetterValue C D l)) cert =
        Certificate.evalWord
            (fun l => delta G (collectionLetterValue C D l)) before *
          Certificate.eval
            (fun l => delta G (collectionLetterValue C D l)) source ∧
      Certificate.AllWords OrderedWord cert ∧
      Certificate.MinWeight (collectionLetterWeight C D)
        (Certificate.weight (collectionLetterWeight C D) before + sourceWeight)
        cert ∧
      Certificate.AllWords (fun output =>
        CollectionExponentLT C D (wordExponent C D output)
          (wordExponent C D original)) cert := by
  classical
  let value : CollectionLetter C D → ZG G :=
    fun l => delta G (collectionLetterValue C D l)
  let replacement : List (CollectionLetter C D) →
      Certificate.Cert (CollectionLetter C D) := fun word =>
    initialCollectCert C D hclass selected word
  let tailCert := Certificate.bind source replacement
  let cert := Certificate.context before [] tailCert
  have htailEval : Certificate.eval value tailCert =
      Certificate.eval value source := by
    apply Certificate.eval_bind value source replacement
    intro term hterm
    exact initialCollectCert_eval C D hclass selected
      (hsourceAtLeast term hterm)
  have htailOrdered : Certificate.AllWords OrderedWord tailCert := by
    dsimp only [tailCert]
    apply Certificate.allWords_bind (P := OrderedWord) source replacement
    intro term hterm
    exact initialCollectCert_ordered C D hclass selected
      (hsourceAtLeast term hterm)
  have htailAtLeast : Certificate.AllWords (AtLeast selected) tailCert := by
    dsimp only [tailCert]
    apply Certificate.allWords_bind (P := AtLeast selected) source replacement
    intro term hterm
    exact initialCollectCert_atLeast C D hclass selected
      (hsourceAtLeast term hterm)
  have htailCount : Certificate.AllWords (fun output =>
      output.count selected < original.count selected) tailCert := by
    dsimp only [tailCert]
    apply Certificate.allWords_bind
      (P := fun output => output.count selected < original.count selected)
      source replacement
    intro term hterm output houtput
    exact (initialCollectCert_count_le C D hclass selected
      (hsourceAtLeast term hterm) output houtput).trans_lt
        (hsourceCount term hterm)
  have htailWeight : Certificate.MinWeight
      (collectionLetterWeight C D) sourceWeight tailCert := by
    dsimp only [tailCert]
    apply Certificate.minWeight_bind (collectionLetterWeight C D)
      source replacement hsourceWeight
    intro term hterm
    exact initialCollectCert_minWeight C D hclass selected
      (hsourceAtLeast term hterm)
  refine ⟨cert, ?_, ?_, ?_, ?_⟩
  · simp only [cert, Certificate.eval_context, Certificate.evalWord_nil,
      mul_one]
    exact congrArg (Certificate.evalWord value before * ·) htailEval
  · intro term hterm
    simp only [cert, Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨tailTerm, htailTerm, rfl⟩
    simp only [List.append_nil]
    change (before ++ tailTerm.2).Pairwise (fun a b => a ≤ b)
    rw [List.pairwise_append]
    refine ⟨hbeforeOrdered, htailOrdered tailTerm htailTerm, ?_⟩
    intro a ha b hb
    exact (hbefore a ha).le.trans (htailAtLeast tailTerm htailTerm b hb)
  · have hctx := Certificate.minWeight_context
      (collectionLetterWeight C D) before [] htailWeight
    simpa only [cert, Certificate.weight, List.map_nil, List.sum_nil,
      Nat.add_zero] using hctx
  · intro term hterm
    simp only [cert, Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨tailTerm, htailTerm, rfl⟩
    simp only [List.append_nil]
    apply collectionExponentLT_of_first_changed C D selected
    · intro l hls
      have htailZero : tailTerm.2.count l = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (not_lt_of_ge (htailAtLeast tailTerm htailTerm l hl)) hls
      simp only [wordExponent, List.count_append, htailZero, add_zero]
      exact (horiginalEarlier l hls).symm
    · have hbeforeZero : before.count selected = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (lt_irrefl selected) (hbefore selected hl)
      simpa only [wordExponent, List.count_append, hbeforeZero, zero_add] using
        htailCount tailTerm htailTerm

noncomputable def xxyLetterClass (i j : Fin C.s) (hij : i ≤ j) :
    CollectionLetter C D → PresentationQuotient C D
  | .y k => relationClass C D
      (CoordinateModule.xxyUnit C D (WeakPair.mk i j hij) k)
  | _ => 0

/-- With two fixed outside X letters, a normal word in the higher layers
contributes only its singleton Y terms in total weight at most four. -/
theorem expectedCertificate_context_xx_deltaProduct_yzcentral
    (i j : Fin C.s) (hij : i ≤ j)
    (word : List (CollectionLetter C D))
    (hletters : ∀ l ∈ word, (∃ k, l = .y k) ∨
      (∃ z, l = .z z) ∨ (∃ m, l = .central m)) :
    expectedCertificate C D
        (Certificate.context [.x i, .x j] [] (deltaProductCert word)) =
      (word.map (xxyLetterClass C D i j hij)).sum := by
  induction word with
  | nil => simp [deltaProductCert, Certificate.context]
  | cons head tail ih =>
      have hhead := hletters head (by simp)
      have htail : ∀ l ∈ tail, (∃ k, l = .y k) ∨
          (∃ z, l = .z z) ∨ (∃ m, l = .central m) := by
        intro l hl
        exact hletters l (by simp [hl])
      have ihTail := ih htail
      have hproduct : expectedCertificate C D
          (Certificate.context [.x i, .x j] []
            (Certificate.product [(1, [head])]
              (deltaProductCert tail))) = 0 := by
        apply expectedCertificate_eq_zero_of_allWords C D
        intro term hterm
        apply expectedWord_eq_zero_of_weight_ge_five C D
        simp only [Certificate.context, List.mem_map] at hterm
        rcases hterm with ⟨source, hsource, rfl⟩
        simp only [Certificate.product, List.mem_flatMap,
          List.mem_map] at hsource
        rcases hsource with ⟨left, hleft, right, hright, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hleft
        subst left
        rcases right with ⟨coefficient, rightWord⟩
        have hnonempty := (allWords_deltaProductCert
          (word := tail) (P := fun _ => True) (by simp))
            (coefficient, rightWord) hright |>.1
        cases rightWord with
        | nil => exact (hnonempty rfl).elim
        | cons next rest =>
            have hnext := htail next
              ((allWords_deltaProductCert
                (word := tail) (P := fun l => l ∈ tail) (by simp))
                  (coefficient, next :: rest) hright |>.2 next (by simp))
            rcases hhead with ⟨k, rfl⟩ | ⟨z, rfl⟩ | ⟨m, rfl⟩ <;>
              rcases hnext with ⟨k', rfl⟩ | ⟨z', rfl⟩ | ⟨m', rfl⟩ <;>
              simp [Certificate.weight, collectionLetterWeight] <;> omega
      have hsingle : expectedWord C D [.x i, .x j, head] =
          xxyLetterClass C D i j hij head := by
        rcases hhead with ⟨k, rfl⟩ | ⟨z, rfl⟩ | ⟨m, rfl⟩
        · exact expectedWord_xxy C D i j k hij
        · simp [expectedWord, wordCoordinate, relationClass, xxyLetterClass]
        · simp [expectedWord, wordCoordinate, relationClass, xxyLetterClass]
      simp only [deltaProductCert, Certificate.context,
        List.map_append, List.map_cons, List.map_nil, List.append_nil,
        expectedCertificate_append, expectedCertificate_cons,
        expectedCertificate_nil, one_smul, List.sum_cons, add_zero]
      have htailContext :
          (deltaProductCert tail).map
              (fun term => (term.1, [.x i, .x j] ++ term.2)) =
            Certificate.context [.x i, .x j] [] (deltaProductCert tail) := by
        simp [Certificate.context]
      have hproductContext :
          (Certificate.product [(1, [head])] (deltaProductCert tail)).map
              (fun term => (term.1, [.x i, .x j] ++ term.2)) =
            Certificate.context [.x i, .x j] []
              (Certificate.product [(1, [head])]
                (deltaProductCert tail)) := by
        simp [Certificate.context]
      rw [htailContext, hproductContext, ihTail, hproduct]
      simpa using congrArg
        (fun x => x + (tail.map (xxyLetterClass C D i j hij)).sum) hsingle

theorem expectedCertificate_context_xx_higherPower_x
    (hclass : gamma G 5 = ⊥) (i j a : Fin C.s) (hij : i ≤ j) :
    expectedCertificate C D
        (Certificate.context [.x i, .x j] []
          (higherPowerCert C D (.x a))) =
      relationClass C D (Bxxy C D a (WeakPair.mk i j hij)) := by
  have hexponent : collectionExponent C D (C.x a ^ C.d a) =
      xPowerBasicExponent C D a := by
    apply (basicGroupWordEquiv C D).injective
    change basicGroupWord C D (collectionExponent C D (C.x a ^ C.d a)) =
      basicGroupWord C D (xPowerBasicExponent C D a)
    rw [basicGroupWord_collectionExponent,
      basicGroupWord_xPowerBasicExponent C D hclass]
  have hletters : ∀ l ∈ collectionWord C D (xPowerBasicExponent C D a),
      (∃ k, l = .y k) ∨ (∃ z, l = .z z) ∨
        (∃ m, l = .central m) := by
    have hx : orderedPowerWord
        (BasicLetter.x : Fin C.s → CollectionLetter C D)
        (fun b => ((xPowerBasicExponent C D a).xExp b).val) = [] := by
      simp [xPowerBasicExponent, orderedPowerWord]
    intro l hl
    rw [collectionWord, hx] at hl
    simp only [List.nil_append, List.mem_append] at hl
    rcases hl with (hy | hz) | hc
    · rcases List.mem_flatMap.mp hy with ⟨k, _hk, hrep⟩
      exact Or.inl ⟨k, List.eq_of_mem_replicate hrep⟩
    · rcases List.mem_flatMap.mp hz with ⟨z, _hz, hrep⟩
      exact Or.inr (Or.inl ⟨z, List.eq_of_mem_replicate hrep⟩)
    · rcases List.mem_flatMap.mp hc with ⟨m, _hm, hrep⟩
      exact Or.inr (Or.inr ⟨m, List.eq_of_mem_replicate hrep⟩)
  rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
  simp only [collectionLetterValue, collectionLetterModulus]
  rw [normalCollectionWord, hexponent,
    expectedCertificate_context_xx_deltaProduct_yzcentral C D i j hij _ hletters]
  rw [collectionWord]
  have hx : orderedPowerWord
      (BasicLetter.x : Fin C.s → CollectionLetter C D)
      (fun b => ((xPowerBasicExponent C D a).xExp b).val) = [] := by
    simp [xPowerBasicExponent, orderedPowerWord]
  have hz : ((orderedPowerWord
      (BasicLetter.z : Fin C.r → CollectionLetter C D)
      (fun l => ((xPowerBasicExponent C D a).zExp l).val)).map
        (xxyLetterClass C D i j hij)).sum = 0 := by
    apply List.sum_eq_zero
    intro value hvalue
    rcases List.mem_map.mp hvalue with ⟨letter, hletter, rfl⟩
    rcases List.mem_flatMap.mp hletter with ⟨l, _hl, hrep⟩
    have : letter = .z l := List.eq_of_mem_replicate hrep
    subst letter
    rfl
  have hc : ((orderedPowerWord
      (BasicLetter.central : Fin D.q → CollectionLetter C D)
      (fun m => ((xPowerBasicExponent C D a).centralExp m).val)).map
        (xxyLetterClass C D i j hij)).sum = 0 := by
    apply List.sum_eq_zero
    intro value hvalue
    rcases List.mem_map.mp hvalue with ⟨letter, hletter, rfl⟩
    rcases List.mem_flatMap.mp hletter with ⟨m, _hm, hrep⟩
    have : letter = .central m := List.eq_of_mem_replicate hrep
    subst letter
    rfl
  rw [hx]
  simp only [List.nil_append, List.map_append, List.sum_append]
  rw [sum_map_orderedPowerWord_nsmul, hz, hc, add_zero]
  simp only [add_zero]
  rw [Bxxy, relationClass, map_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  simp only [xPowerBasicExponent, boundedIntFin, xxyLetterClass]
  rw [← natCast_zsmul, Int.toNat_of_nonneg (C.b_nonneg a k)]
  rw [relationClass, ← map_zsmul]

noncomputable def weakCommPowerCert (i j : Fin C.s) (hij : i ≤ j) :
    Certificate.Cert (CollectionLetter C D) :=
  if h : i < j then commPowerCert C D (StrictPair.mk i j h) else []

theorem commR_pow_self (x : G) (n : ℕ) : commR (x ^ n) x = 1 := by
  exact commR_eq_one_iff_commute.mpr ((Commute.refl x).pow_left n)

theorem eval_weakCommPowerCert (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) (hij : i ≤ j) :
    Certificate.eval (fun l => delta G (collectionLetterValue C D l))
        (weakCommPowerCert C D i j hij) =
      delta G (commR (C.x i ^ C.d i) (C.x j)) := by
  rw [weakCommPowerCert]
  split_ifs with h
  · exact eval_commPowerCert C D hclass (StrictPair.mk i j h)
  · have hji : j ≤ i := le_of_not_gt h
    have heq : j = i := le_antisymm hji hij
    subst j
    simp [commR_pow_self]

theorem minWeight_weakCommPowerCert (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) (hij : i ≤ j) :
    Certificate.MinWeight (collectionLetterWeight C D) 3
      (weakCommPowerCert C D i j hij) := by
  rw [weakCommPowerCert]
  split_ifs with h
  · exact minWeight_commPowerCert C D hclass (StrictPair.mk i j h)
  · simp [Certificate.MinWeight, Certificate.AllWords]

theorem allWords_weakCommPowerCert_later (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) (hij : i ≤ j) :
    Certificate.AllWords (LaterThan (.x i))
      (weakCommPowerCert C D i j hij) := by
  rw [weakCommPowerCert]
  split_ifs with h
  · exact allWords_commPowerCert_later C D hclass (StrictPair.mk i j h)
  · simp [Certificate.AllWords]

theorem allWords_weakCommPowerCert_ordered (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) (hij : i ≤ j) :
    Certificate.AllWords OrderedWord (weakCommPowerCert C D i j hij) := by
  rw [weakCommPowerCert]
  split_ifs with h
  · exact allWords_commPowerCert_ordered C D hclass (StrictPair.mk i j h)
  · simp [Certificate.AllWords]

theorem expectedCertificate_context_x_weakCommPowerCert
    (hclass : gamma G 5 = ⊥) (a i j : Fin C.s) (hij : i ≤ j) :
    expectedCertificate C D
        (Certificate.context [.x a] [] (weakCommPowerCert C D i j hij)) =
      relationClass C D (alphaXZ C D i j a) := by
  rw [weakCommPowerCert]
  split_ifs with h
  · exact expectedCertificate_context_x_commPowerCert C D hclass a
      (StrictPair.mk i j h)
  · have heq : j = i := le_antisymm (le_of_not_gt h) hij
    subst j
    simp [Certificate.context, C.alpha_diag, alphaXZ, relationClass]

noncomputable def weakTriplePowerCert (q : WeakTriple C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  if h : q.i < q.j then
    normalDifferenceCert C D (triplePowerCommutator C q : G)
  else []

theorem eval_weakTriplePowerCert (q : WeakTriple C.s) :
    Certificate.eval (fun l => delta G (collectionLetterValue C D l))
        (weakTriplePowerCert C D q) =
      delta G (triplePowerCommutator C q : G) := by
  rw [weakTriplePowerCert]
  split_ifs with h
  · exact eval_normalDifferenceCert C D _
  · have heq : q.j = q.i := le_antisymm (le_of_not_gt h) q.2.1
    have hcomm : commR (C.x q.i ^ C.d q.i) (C.x q.j) = 1 := by
      rw [heq]
      exact commR_pow_self _ _
    simp [triplePowerCommutator, hcomm, commR_one_left]

theorem minWeight_weakTriplePowerCert (q : WeakTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 4
      (weakTriplePowerCert C D q) := by
  rw [weakTriplePowerCert]
  split_ifs with h
  · rw [normalDifferenceCert]
    apply minWeight_deltaProductCert
    · omega
    · exact normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
        (by omega : 4 ≤ 4) (triplePowerCommutator C q).2
  · simp [Certificate.MinWeight, Certificate.AllWords]

theorem allWords_weakTriplePowerCert_later (q : WeakTriple C.s) :
    Certificate.AllWords (LaterThan (.x q.i))
      (weakTriplePowerCert C D q) := by
  rw [weakTriplePowerCert]
  split_ifs with h
  · rw [normalDifferenceCert]
    apply allWords_deltaProductCert_laterThan
    intro l hl
    apply collectionLetter_lt_of_weight_lt C D
    have hw := normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
      (by omega : 4 ≤ 4) (triplePowerCommutator C q).2 l hl
    change 1 < collectionLetterWeight C D l
    omega
  · simp [Certificate.AllWords]

theorem allWords_weakTriplePowerCert_ordered (q : WeakTriple C.s) :
    Certificate.AllWords OrderedWord (weakTriplePowerCert C D q) := by
  rw [weakTriplePowerCert]
  split_ifs with h
  · rw [normalDifferenceCert]
    exact allWords_deltaProductCert_ordered C D _
      (collectionWord_ordered C D _)
  · simp [Certificate.AllWords]

theorem expectedCertificate_weakTriplePowerCert (q : WeakTriple C.s) :
    expectedCertificate C D (weakTriplePowerCert C D q) =
      relationClass C D
        (CoordinateModule.centralElement C D (triplePowerCommutator C q)) := by
  rw [weakTriplePowerCert]
  split_ifs with h
  · exact expectedCertificate_normalDifference_gamma4 C D
      (triplePowerCommutator C q)
  · have heq : q.j = q.i := le_antisymm (le_of_not_gt h) q.2.1
    have hcomm : commR (C.x q.i ^ C.d q.i) (C.x q.j) = 1 := by
      rw [heq]
      exact commR_pow_self _ _
    have htriple : triplePowerCommutator C q = 1 := by
      apply Subtype.ext
      simp [triplePowerCommutator, hcomm, commR_one_left]
    rw [htriple, CoordinateModule.centralElement_one]
    exact map_zero (relationSubmodule C D).mkQ

noncomputable def firstXXDisplayedCert (q : PrimeTriple C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  let pij := StrictPair.mk q.i q.j q.2.1
  let pik := StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2)
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  Certificate.context [.x q.j, .x q.k] []
      (higherPowerCert C D (.x q.i)) ++
    Certificate.context [.x q.j] [] (commPowerCert C D pik) ++
    Certificate.context [.x q.k] [] (commPowerCert C D pij) ++
    normalDifferenceCert C D (triplePowerCommutator C qw : G)

noncomputable def firstXXErrorSource (q : PrimeTriple C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  let pij := StrictPair.mk q.i q.j q.2.1
  let pik := StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2)
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  twoInterchangeErrorCert C D (higherPowerCert C D (.x q.i))
    (.x q.j) (.x q.k) (commPowerCert C D pij)
    (commPowerCert C D pik)
    (normalDifferenceCert C D (triplePowerCommutator C qw : G))

theorem eval_firstXXDisplayed_add_error (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.eval (fun l => delta G (collectionLetterValue C D l))
        (firstXXDisplayedCert C D q ++ firstXXErrorSource C D q) =
      delta G (C.x q.i ^ C.d q.i) * delta G (C.x q.j) *
        delta G (C.x q.k) := by
  let value : CollectionLetter C D → ZG G :=
    fun l => delta G (collectionLetterValue C D l)
  let pij := StrictPair.mk q.i q.j q.2.1
  let pik := StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2)
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  let A := delta G (C.x q.i ^ C.d q.i)
  let B := delta G (C.x q.j)
  let K := delta G (C.x q.k)
  let Q := delta G (commR (C.x q.i ^ C.d q.i) (C.x q.j))
  let R := delta G (commR (C.x q.i ^ C.d q.i) (C.x q.k))
  let T := delta G
    (commR (commR (C.x q.i ^ C.d q.i) (C.x q.j)) (C.x q.k))
  have hA : Certificate.eval value (higherPowerCert C D (.x q.i)) = A :=
    eval_higherPowerCert C D hclass _
  have hQ : Certificate.eval value
      (commPowerCert C D (StrictPair.mk q.i q.j q.2.1)) = Q :=
    eval_commPowerCert C D hclass (StrictPair.mk q.i q.j q.2.1)
  have hR : Certificate.eval value
      (commPowerCert C D
        (StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2))) = R :=
    eval_commPowerCert C D hclass
      (StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2))
  have hT : Certificate.eval value
      (normalDifferenceCert C D
        (triplePowerCommutator C
          (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2) : G)) = T := by
    exact eval_normalDifferenceCert C D _
  have hB : Certificate.evalWord value [.x q.j] = B := by
    simp [value, B, collectionLetterValue]
  have hK : Certificate.evalWord value [.x q.k] = K := by
    simp [value, K, collectionLetterValue]
  have hBK : Certificate.evalWord value [.x q.j, .x q.k] = B * K := by
    simp [value, B, K, collectionLetterValue]
  have hdelta := delta_two_interchange (G := G)
    (C.x q.i ^ C.d q.i) (C.x q.j) (C.x q.k)
  change Certificate.eval value
      (firstXXDisplayedCert C D q ++ firstXXErrorSource C D q) = A * B * K
  simp only [firstXXDisplayedCert, firstXXErrorSource,
    Certificate.eval_append, Certificate.eval_context,
    Certificate.evalWord_nil, mul_one, hA, hQ, hR, hT, hB, hK, hBK,
    eval_twoInterchangeErrorCert]
  exact hdelta.symm

theorem expectedCertificate_firstXXDisplayedCert
    (hclass : gamma G 5 = ⊥) (q : PrimeTriple C.s) :
    expectedCertificate C D (firstXXDisplayedCert C D q) =
      relationClass C D
        (Bxxy C D q.i (WeakPair.mk q.j q.k q.2.2) +
          alphaXZ C D q.i q.k q.j +
          alphaXZ C D q.i q.j q.k +
          CoordinateModule.centralElement C D
            (triplePowerCommutator C
              (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2))) := by
  let pij := StrictPair.mk q.i q.j q.2.1
  let pik := StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2)
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  rw [firstXXDisplayedCert, expectedCertificate_append,
    expectedCertificate_append, expectedCertificate_append,
    expectedCertificate_context_xx_higherPower_x C D hclass
      q.j q.k q.i q.2.2,
    expectedCertificate_context_x_commPowerCert C D hclass q.j pik,
    expectedCertificate_context_x_commPowerCert C D hclass q.k pij,
    expectedCertificate_normalDifference_gamma4 C D
      (triplePowerCommutator C qw)]
  simp only [pij, pik, qw, StrictPair.mk, StrictPair.i, StrictPair.j,
    relationClass, map_add]

theorem minWeight_singletonLetter (l : CollectionLetter C D) :
    Certificate.MinWeight (collectionLetterWeight C D)
      (collectionLetterWeight C D l) [(1, [l])] := by
  intro term hterm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
  subst term
  simp [Certificate.weight]

theorem singletonXCert_later (i j : Fin C.s) (hij : i < j) :
    Certificate.AllWords (LaterThan (.x i))
      ([(1, [.x j])] : Certificate.Cert (CollectionLetter C D)) := by
  intro term hterm l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
  subst term
  simp only [List.mem_singleton] at hl
  subst l
  change (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val <
    (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val
  simpa using hij

theorem minWeight_firstXXErrorSource (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 5
      (firstXXErrorSource C D q) := by
  let A := higherPowerCert C D (.x q.i)
  let B : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.j])]
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.k])]
  let Q := commPowerCert C D (StrictPair.mk q.i q.j q.2.1)
  let R := commPowerCert C D
    (StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2))
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  let T := normalDifferenceCert C D (triplePowerCommutator C qw : G)
  let middleR := K ++ A ++ Certificate.product K A
  let middleQ := B ++ A ++ Certificate.product B A
  have hA2 : Certificate.MinWeight (collectionLetterWeight C D) 2 A := by
    simpa [A, collectionLetterWeight] using
      minWeight_higherPowerCert C D hclass (.x q.i)
  have hA1 : Certificate.MinWeight (collectionLetterWeight C D) 1 A := by
    intro term hterm
    exact (hA2 term hterm).trans' (by omega)
  have hB1 : Certificate.MinWeight (collectionLetterWeight C D) 1 B := by
    simpa [B, collectionLetterWeight] using
      minWeight_singletonLetter C D (.x q.j)
  have hK1 : Certificate.MinWeight (collectionLetterWeight C D) 1 K := by
    simpa [K, collectionLetterWeight] using
      minWeight_singletonLetter C D (.x q.k)
  have hQ3 : Certificate.MinWeight (collectionLetterWeight C D) 3 Q := by
    exact minWeight_commPowerCert C D hclass _
  have hR3 : Certificate.MinWeight (collectionLetterWeight C D) 3 R := by
    exact minWeight_commPowerCert C D hclass _
  have hT4 : Certificate.MinWeight (collectionLetterWeight C D) 4 T := by
    dsimp only [T, normalDifferenceCert]
    apply minWeight_deltaProductCert
    · omega
    · exact normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
        (by omega : 4 ≤ 4) (triplePowerCommutator C qw).2
  have hmiddleR : Certificate.MinWeight
      (collectionLetterWeight C D) 1 middleR := by
    dsimp only [middleR]
    change Certificate.AllWords (fun word =>
      1 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (K ++ A ++ Certificate.product K A)
    rw [Certificate.allWords_append, Certificate.allWords_append]
    refine ⟨⟨hK1, hA1⟩, ?_⟩
    have hp := Certificate.minWeight_product
      (collectionLetterWeight C D) hK1 hA1
    intro term hterm
    exact (hp term hterm).trans' (by omega)
  have hmiddleQ : Certificate.MinWeight
      (collectionLetterWeight C D) 1 middleQ := by
    dsimp only [middleQ]
    change Certificate.AllWords (fun word =>
      1 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (B ++ A ++ Certificate.product B A)
    rw [Certificate.allWords_append, Certificate.allWords_append]
    refine ⟨⟨hB1, hA1⟩, ?_⟩
    have hp := Certificate.minWeight_product
      (collectionLetterWeight C D) hB1 hA1
    intro term hterm
    exact (hp term hterm).trans' (by omega)
  have hfirst := Certificate.minWeight_product
    (collectionLetterWeight C D) hB1
      (Certificate.minWeight_product (collectionLetterWeight C D)
        hmiddleR hR3)
  have hsecond := Certificate.minWeight_product
    (collectionLetterWeight C D) hmiddleQ
      (Certificate.minWeight_product (collectionLetterWeight C D) hK1 hQ3)
  have hunits : Certificate.MinWeight (collectionLetterWeight C D) 1
      (nonemptyUnitProductCert [B, A, K, Q]) := by
    apply minWeight_nonemptyUnitProductCert
    intro cert hcert
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcert
    rcases hcert with rfl | rfl | rfl | rfl
    · exact hB1
    · exact hA1
    · exact hK1
    · intro term hterm
      exact (hQ3 term hterm).trans' (by omega)
  have hthird := Certificate.minWeight_product
    (collectionLetterWeight C D) hunits hT4
  change Certificate.MinWeight (collectionLetterWeight C D) 5
    (Certificate.product B (Certificate.product middleR R) ++
      Certificate.product middleQ (Certificate.product K Q) ++
      Certificate.product (nonemptyUnitProductCert [B, A, K, Q]) T)
  change Certificate.AllWords (fun word =>
    5 ≤ Certificate.weight (collectionLetterWeight C D) word)
    (Certificate.product B (Certificate.product middleR R) ++
      Certificate.product middleQ (Certificate.product K Q) ++
      Certificate.product (nonemptyUnitProductCert [B, A, K, Q]) T)
  rw [Certificate.allWords_append, Certificate.allWords_append]
  exact ⟨⟨by simpa using hfirst, by simpa using hsecond⟩,
    by simpa using hthird⟩

theorem allWords_firstXXErrorSource_later (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.AllWords (LaterThan (.x q.i))
      (firstXXErrorSource C D q) := by
  let A := higherPowerCert C D (.x q.i)
  let B : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.j])]
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.k])]
  let Q := commPowerCert C D (StrictPair.mk q.i q.j q.2.1)
  let R := commPowerCert C D
    (StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2))
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  let T := normalDifferenceCert C D (triplePowerCommutator C qw : G)
  let middleR := K ++ A ++ Certificate.product K A
  let middleQ := B ++ A ++ Certificate.product B A
  have hA : Certificate.AllWords (LaterThan (.x q.i)) A := by
    exact higherPowerCert_later C D hclass (.x q.i)
  have hB : Certificate.AllWords (LaterThan (.x q.i)) B := by
    exact singletonXCert_later C D q.i q.j q.2.1
  have hK : Certificate.AllWords (LaterThan (.x q.i)) K := by
    exact singletonXCert_later C D q.i q.k (q.2.1.trans_le q.2.2)
  have hQ : Certificate.AllWords (LaterThan (.x q.i)) Q := by
    exact allWords_commPowerCert_later C D hclass _
  have hR : Certificate.AllWords (LaterThan (.x q.i)) R := by
    exact allWords_commPowerCert_later C D hclass _
  have hT : Certificate.AllWords (LaterThan (.x q.i)) T := by
    dsimp only [T, normalDifferenceCert]
    apply allWords_deltaProductCert_laterThan
    intro l hl
    apply collectionLetter_lt_of_weight_lt C D
    have hw := normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
      (by omega : 4 ≤ 4) (triplePowerCommutator C qw).2 l hl
    change 1 < collectionLetterWeight C D l
    omega
  have hmiddleR : Certificate.AllWords (LaterThan (.x q.i)) middleR := by
    dsimp only [middleR]
    rw [Certificate.allWords_append, Certificate.allWords_append]
    exact ⟨⟨hK, hA⟩, allWords_product_letters hK hA⟩
  have hmiddleQ : Certificate.AllWords (LaterThan (.x q.i)) middleQ := by
    dsimp only [middleQ]
    rw [Certificate.allWords_append, Certificate.allWords_append]
    exact ⟨⟨hB, hA⟩, allWords_product_letters hB hA⟩
  have hunits : Certificate.AllWords (LaterThan (.x q.i))
      (nonemptyUnitProductCert [B, A, K, Q]) := by
    apply allWords_nonemptyUnitProductCert_letters
    intro cert hcert
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcert
    rcases hcert with rfl | rfl | rfl | rfl
    · exact hB
    · exact hA
    · exact hK
    · exact hQ
  change Certificate.AllWords (LaterThan (.x q.i))
    (Certificate.product B (Certificate.product middleR R) ++
      Certificate.product middleQ (Certificate.product K Q) ++
      Certificate.product (nonemptyUnitProductCert [B, A, K, Q]) T)
  rw [Certificate.allWords_append, Certificate.allWords_append]
  exact ⟨⟨allWords_product_letters hB
      (allWords_product_letters hmiddleR hR),
    allWords_product_letters hmiddleQ (allWords_product_letters hK hQ)⟩,
    allWords_product_letters hunits hT⟩

theorem allWords_context_letters {P : CollectionLetter C D → Prop}
    (pre suffix : List (CollectionLetter C D))
    (cert : Certificate.Cert (CollectionLetter C D))
    (hpre : ∀ l ∈ pre, P l) (hsuffix : ∀ l ∈ suffix, P l)
    (hcert : Certificate.AllWords (fun word => ∀ l ∈ word, P l) cert) :
    Certificate.AllWords (fun word => ∀ l ∈ word, P l)
      (Certificate.context pre suffix cert) := by
  intro term hterm l hl
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact hpre l hl
    · exact hcert source hsource l hl
  · exact hsuffix l hl

theorem allWords_context_ordered
    (pre : List (CollectionLetter C D))
    (cert : Certificate.Cert (CollectionLetter C D))
    (hpre : OrderedWord pre)
    (hcert : Certificate.AllWords OrderedWord cert)
    (hcross : ∀ a ∈ pre, ∀ term ∈ cert, ∀ b ∈ term.2, a ≤ b) :
    Certificate.AllWords OrderedWord
      (Certificate.context pre [] cert) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [List.append_nil]
  change (pre ++ source.2).Pairwise (fun a b => a ≤ b)
  rw [List.pairwise_append]
  exact ⟨hpre, hcert source hsource,
    fun a ha b hb => hcross a ha source hsource b hb⟩

theorem allWords_firstXXDisplayedCert_later (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.AllWords (LaterThan (.x q.i))
      (firstXXDisplayedCert C D q) := by
  let pij := StrictPair.mk q.i q.j q.2.1
  let pik := StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2)
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  have hj := singletonXCert_later C D q.i q.j q.2.1
  have hk := singletonXCert_later C D q.i q.k
    (q.2.1.trans_le q.2.2)
  have hA := higherPowerCert_later C D hclass (.x q.i)
  have hQ := allWords_commPowerCert_later C D hclass pij
  have hR := allWords_commPowerCert_later C D hclass pik
  have hT : Certificate.AllWords (LaterThan (.x q.i))
      (normalDifferenceCert C D (triplePowerCommutator C qw : G)) := by
    rw [normalDifferenceCert]
    apply allWords_deltaProductCert_laterThan
    intro l hl
    apply collectionLetter_lt_of_weight_lt C D
    have hw := normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
      (by omega : 4 ≤ 4) (triplePowerCommutator C qw).2 l hl
    change 1 < collectionLetterWeight C D l
    omega
  have hjk : ∀ l ∈ ([.x q.j, .x q.k] :
      List (CollectionLetter C D)), (.x q.i) < l := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hj (1, [.x q.j]) (by simp) (.x q.j) (by simp)
    · exact hk (1, [.x q.k]) (by simp) (.x q.k) (by simp)
  change Certificate.AllWords (LaterThan (.x q.i))
    (Certificate.context [.x q.j, .x q.k] []
        (higherPowerCert C D (.x q.i)) ++
      Certificate.context [.x q.j] [] (commPowerCert C D pik) ++
      Certificate.context [.x q.k] [] (commPowerCert C D pij) ++
      normalDifferenceCert C D (triplePowerCommutator C qw : G))
  repeat' rw [Certificate.allWords_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hT⟩
  · exact allWords_context_letters C D _ _ _ hjk (by simp) hA
  · exact allWords_context_letters C D _ _ _
      (by intro l hl; simpa using hj (1, [.x q.j]) (by simp) l hl)
      (by simp) hR
  · exact allWords_context_letters C D _ _ _
      (by intro l hl; simpa using hk (1, [.x q.k]) (by simp) l hl)
      (by simp) hQ

theorem minWeight_firstXXDisplayedCert (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 4
      (firstXXDisplayedCert C D q) := by
  let pij := StrictPair.mk q.i q.j q.2.1
  let pik := StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2)
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  have hA := minWeight_higherPowerCert C D hclass (.x q.i)
  have hQ := minWeight_commPowerCert C D hclass pij
  have hR := minWeight_commPowerCert C D hclass pik
  have hT : Certificate.MinWeight (collectionLetterWeight C D) 4
      (normalDifferenceCert C D (triplePowerCommutator C qw : G)) := by
    rw [normalDifferenceCert]
    apply minWeight_deltaProductCert
    · omega
    · exact normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
        (by omega : 4 ≤ 4) (triplePowerCommutator C qw).2
  have hActx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x q.j, .x q.k] [] hA
  have hRctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x q.j] [] hR
  have hQctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x q.k] [] hQ
  change Certificate.AllWords (fun word =>
    4 ≤ Certificate.weight (collectionLetterWeight C D) word)
    (Certificate.context [.x q.j, .x q.k] []
        (higherPowerCert C D (.x q.i)) ++
      Certificate.context [.x q.j] [] (commPowerCert C D pik) ++
      Certificate.context [.x q.k] [] (commPowerCert C D pij) ++
      normalDifferenceCert C D (triplePowerCommutator C qw : G))
  repeat' rw [Certificate.allWords_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hT⟩
  · simpa [Certificate.weight, collectionLetterWeight] using hActx
  · simpa [Certificate.weight, collectionLetterWeight] using hRctx
  · simpa [Certificate.weight, collectionLetterWeight] using hQctx

theorem allWords_firstXXDisplayedCert_ordered (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.AllWords OrderedWord (firstXXDisplayedCert C D q) := by
  let pij := StrictPair.mk q.i q.j q.2.1
  let pik := StrictPair.mk q.i q.k (q.2.1.trans_le q.2.2)
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  have hAord := allWords_deltaProductCert_ordered C D _
    (collectionWord_ordered C D (collectionExponent C D
      (C.x q.i ^ C.d q.i)))
  have hAord' : Certificate.AllWords OrderedWord
      (higherPowerCert C D (.x q.i)) := by
    rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
    exact hAord
  have hQord := allWords_commPowerCert_ordered C D hclass pij
  have hRord := allWords_commPowerCert_ordered C D hclass pik
  have hTord : Certificate.AllWords OrderedWord
      (normalDifferenceCert C D (triplePowerCommutator C qw : G)) := by
    rw [normalDifferenceCert]
    exact allWords_deltaProductCert_ordered C D _
      (collectionWord_ordered C D _)
  have hAletters := allWords_higherPower_x_letters_weight_ge_two
    C D hclass q.i
  have hQletters := allWords_commPowerCert_letters_weight_ge_three
    C D hclass pij
  have hRletters := allWords_commPowerCert_letters_weight_ge_three
    C D hclass pik
  have hjkOrdered : OrderedWord
      ([.x q.j, .x q.k] : List (CollectionLetter C D)) := by
    have h : (BasicLetter.x q.j : CollectionLetter C D) ≤ .x q.k := by
      change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
      simpa using q.2.2
    simpa [OrderedWord] using h
  have hActx := allWords_context_ordered C D [.x q.j, .x q.k]
    (higherPowerCert C D (.x q.i)) hjkOrdered hAord' (by
      intro a ha term hterm b hb
      have hb2 := hAletters term hterm b hb
      rcases List.mem_cons.mp ha with rfl | ha
      · apply (collectionLetter_lt_of_weight_lt C D ?_).le
        change 1 < collectionLetterWeight C D b
        omega
      · have ha' : a = .x q.k := by simpa using ha
        subst a
        apply (collectionLetter_lt_of_weight_lt C D ?_).le
        change 1 < collectionLetterWeight C D b
        omega)
  have hRctx := allWords_context_ordered C D [.x q.j]
    (commPowerCert C D pik) (by simp [OrderedWord]) hRord (by
      intro a ha term hterm b hb
      have hb3 := hRletters term hterm b hb
      have ha' : a = .x q.j := by simpa using ha
      subst a
      apply (collectionLetter_lt_of_weight_lt C D ?_).le
      change 1 < collectionLetterWeight C D b
      omega)
  have hQctx := allWords_context_ordered C D [.x q.k]
    (commPowerCert C D pij) (by simp [OrderedWord]) hQord (by
      intro a ha term hterm b hb
      have hb3 := hQletters term hterm b hb
      have ha' : a = .x q.k := by simpa using ha
      subst a
      apply (collectionLetter_lt_of_weight_lt C D ?_).le
      change 1 < collectionLetterWeight C D b
      omega)
  change Certificate.AllWords OrderedWord
    (Certificate.context [.x q.j, .x q.k] []
        (higherPowerCert C D (.x q.i)) ++
      Certificate.context [.x q.j] [] (commPowerCert C D pik) ++
      Certificate.context [.x q.k] [] (commPowerCert C D pij) ++
      normalDifferenceCert C D (triplePowerCommutator C qw : G))
  repeat' rw [Certificate.allWords_append]
  exact ⟨⟨⟨hActx, hRctx⟩, hQctx⟩, hTord⟩

theorem allWords_later_smaller_fullPowerSuffix
    (selected : CollectionLetter C D)
    (suffix : List (CollectionLetter C D))
    (hsuffix : AtLeast selected suffix)
    (cert : Certificate.Cert (CollectionLetter C D))
    (hlater : Certificate.AllWords (LaterThan selected) cert) :
    Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          (List.replicate (collectionLetterModulus C D selected) selected ++
            suffix))) cert := by
  intro term hterm
  apply collectionExponentLT_of_first_changed C D selected
  · intro l hls
    have hwordZero : term.2.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (hlater term hterm l hl).le) hls
    have hsuffixZero : suffix.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (hsuffix l hl)) hls
    have hne : selected ≠ l := ne_of_gt hls
    simp [wordExponent, List.count_append, hwordZero, hsuffixZero,
      List.count_replicate, hne]
  · have hwordZero : term.2.count selected = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (lt_irrefl selected) (hlater term hterm selected hl)
    have hm := collectionLetterModulus_ge_two C D selected
    simp [wordExponent, List.count_append, hwordZero]
    omega

theorem allWords_firstXXLower_ordered (q : PrimeTriple C.s) :
    Certificate.AllWords OrderedWord
      (Certificate.context ([] : List (CollectionLetter C D))
        [.x q.j, .x q.k]
        (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [lowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨n, _hn, rfl⟩
  change (List.replicate (n + 1) (BasicLetter.x q.i) ++
    [(BasicLetter.x q.j : CollectionLetter C D), .x q.k]).Pairwise
      (fun a b => a ≤ b)
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
  · have h : (BasicLetter.x q.j : CollectionLetter C D) ≤ .x q.k := by
      change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
      simpa using q.2.2
    simpa [OrderedWord] using h
  · intro a ha b hb
    have hai : a = (BasicLetter.x q.i : CollectionLetter C D) := by
      simpa using ha
    subst a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
      simpa using q.2.1.le
    · change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
      simpa using (q.2.1.trans_le q.2.2).le

theorem minWeight_firstXXLower (q : PrimeTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 3
      (Certificate.context ([] : List (CollectionLetter C D))
        [.x q.j, .x q.k]
        (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))) := by
  have hbase := minWeight_lowerBinomialCert
    (collectionLetterWeight C D) (.x q.i) (C.d q.i)
  have hctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [] [.x q.j, .x q.k] hbase
  simpa [Certificate.weight, collectionLetterWeight] using hctx

theorem allWords_firstXXLower_smaller (q : PrimeTriple C.s) :
    Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k])))
      (Certificate.context ([] : List (CollectionLetter C D))
        [.x q.j, .x q.k]
        (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [lowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨n, hn, rfl⟩
  apply collectionExponentLT_of_first_changed C D (.x q.i)
  · intro l hli
    have hne : (.x q.i : CollectionLetter C D) ≠ l := ne_of_gt hli
    have hlj : l ≠ .x q.j := by
      intro heq
      subst l
      have hx : (.x q.i : CollectionLetter C D) < .x q.j := by
        change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val <
          (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
        simpa using q.2.1
      exact (not_lt_of_ge hli.le) hx
    have hlk : l ≠ .x q.k := by
      intro heq
      subst l
      have hx : (.x q.i : CollectionLetter C D) < .x q.k := by
        change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val <
          (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
        simpa using q.2.1.trans_le q.2.2
      exact (not_lt_of_ge hli.le) hx
    simp [wordExponent, List.count_append, List.count_replicate,
      hne, ]
  · have hneij : (.x q.i : CollectionLetter C D) ≠ .x q.j := by
      intro heq
      exact q.2.1.ne (BasicLetter.x.inj heq)
    have hneik : (.x q.i : CollectionLetter C D) ≠ .x q.k := by
      intro heq
      exact (q.2.1.trans_le q.2.2).ne (BasicLetter.x.inj heq)
    have hnlt : n + 1 < C.d q.i := by
      have hn' : n < C.d q.i - 1 := by simpa using hn
      have hd := C.d_ge_two q.i
      omega
    simp [wordExponent, List.count_append, 
      ]
    exact hnlt

theorem expectedCertificate_firstXXLower (q : PrimeTriple C.s) :
    expectedCertificate C D
        (Certificate.context ([] : List (CollectionLetter C D))
          [.x q.j, .x q.k]
          (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))) =
      (C.d q.i : ℤ) • relationClass C D
          (CoordinateModule.cubicUnit C D
            (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2)) +
        (if 1 < C.d q.i - 1 then
          binomZ (C.d q.i) 2 • relationClass C D
            (CoordinateModule.quarticUnit C D
              (WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2))
        else 0) := by
  simp only [lowerBinomialCert, Certificate.context, List.map_map,
    expectedCertificate]
  let f : ℕ → PresentationQuotient C D :=
    ((fun term : ℤ × List (CollectionLetter C D) =>
        term.1 • expectedWord C D term.2) ∘
      (fun term : ℤ × List (CollectionLetter C D) =>
        (term.1, [] ++ term.2 ++ [.x q.j, .x q.k])) ∘
      fun n => ((Nat.choose (C.d q.i) (n + 1) : ℤ),
        List.replicate (n + 1) (.x q.i)))
  change (((Finset.range (C.d q.i - 1)).toList.map f).sum) = _
  rw [Finset.sum_map_toList,
    sum_range_eq_first_two_of_tail_zero f (C.d q.i - 1)]
  · have hf0 : f 0 = (C.d q.i : ℤ) • relationClass C D
        (CoordinateModule.cubicUnit C D
          (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2)) := by
      dsimp [f]
      simp only [Nat.choose_one_right, 
        ]
      rw [expectedWord_cubic C D q.i q.j q.k q.2.1.le q.2.2]
    have hf1 : f 1 = binomZ (C.d q.i) 2 • relationClass C D
        (CoordinateModule.quarticUnit C D
          (WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2)) := by
      dsimp [f]
      rw [expectedWord_quartic C D q.i q.i q.j q.k le_rfl
        q.2.1.le q.2.2]
      rfl
    rw [hf0, hf1]
    have hd := C.d_ge_two q.i
    simp [show 0 < C.d q.i - 1 by omega]
  · intro n hn
    dsimp [f]
    rw [expectedWord_eq_zero_of_weight_ge_five C D, smul_zero]
    simp [Certificate.weight, collectionLetterWeight]
    omega

theorem expectedCertificate_firstXXDisplayed_eq_relationLeft
    (hclass : gamma G 5 = ⊥) (q : PrimeTriple C.s) :
    expectedCertificate C D (firstXXDisplayedCert C D q) =
      (C.d q.i : ℤ) • relationClass C D
          (CoordinateModule.cubicUnit C D
            (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2)) +
        binomZ (C.d q.i) 2 • relationClass C D
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2)) := by
  let qw := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2
  have hrel : relationClass C D (relationV C D qw) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relationSubmodule C D)).2
      (relationV_mem_relationSubmodule C D qw)
  simp only [relationV, relationClass, map_sub, map_add, map_zsmul] at hrel
  rw [expectedCertificate_firstXXDisplayedCert C D hclass q]
  simp only [relationClass, map_add]
  change
    (C.d q.i : ℤ) • (relationSubmodule C D).mkQ
          (CoordinateModule.cubicUnit C D qw) +
        binomZ (C.d q.i) 2 • (relationSubmodule C D).mkQ
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2)) -
      (relationSubmodule C D).mkQ
        (Bxxy C D q.i (WeakPair.mk q.j q.k q.2.2)) -
      (relationSubmodule C D).mkQ (alphaXZ C D q.i q.k q.j) -
      (relationSubmodule C D).mkQ (alphaXZ C D q.i q.j q.k) -
      (relationSubmodule C D).mkQ
        (CoordinateModule.centralElement C D
          (triplePowerCommutator C qw)) = 0 at hrel
  have hrel' :
      (C.d q.i : ℤ) • (relationSubmodule C D).mkQ
            (CoordinateModule.cubicUnit C D
              (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2)) +
          binomZ (C.d q.i) 2 • (relationSubmodule C D).mkQ
            (CoordinateModule.quarticUnit C D
              (WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2)) -
        (relationSubmodule C D).mkQ
          (Bxxy C D q.i (WeakPair.mk q.j q.k q.2.2)) -
        (relationSubmodule C D).mkQ (alphaXZ C D q.i q.k q.j) -
        (relationSubmodule C D).mkQ (alphaXZ C D q.i q.j q.k) -
        (relationSubmodule C D).mkQ
          (CoordinateModule.centralElement C D
            (triplePowerCommutator C
              (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2))) = 0 := by
    simpa only [qw] using hrel
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    _ = (C.d q.i : ℤ) • (relationSubmodule C D).mkQ
            (CoordinateModule.cubicUnit C D
              (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2)) +
          binomZ (C.d q.i) 2 • (relationSubmodule C D).mkQ
            (CoordinateModule.quarticUnit C D
              (WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2)) -
        (relationSubmodule C D).mkQ
          (Bxxy C D q.i (WeakPair.mk q.j q.k q.2.2)) -
        (relationSubmodule C D).mkQ (alphaXZ C D q.i q.k q.j) -
        (relationSubmodule C D).mkQ (alphaXZ C D q.i q.j q.k) -
        (relationSubmodule C D).mkQ
          (CoordinateModule.centralElement C D
            (triplePowerCommutator C
              (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2))) := by abel
    _ = 0 := hrel'

theorem expectedCertificate_firstXXFullCert
    (hclass : gamma G 5 = ⊥) (q : PrimeTriple C.s)
    (error : Certificate.Cert (CollectionLetter C D))
    (herror : expectedCertificate C D error = 0) :
    expectedCertificate C D
        (firstXXDisplayedCert C D q ++ error ++ Certificate.scale (-1)
          (Certificate.context [] [.x q.j, .x q.k]
            (lowerBinomialCert (.x q.i) (C.d q.i)))) =
      expectedWord C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k]) := by
  rw [expectedCertificate_append, expectedCertificate_append,
    expectedCertificate_firstXXDisplayed_eq_relationLeft C D hclass q,
    herror, expectedCertificate_scale, expectedCertificate_firstXXLower C D q]
  simp only [add_zero, neg_smul]
  have hd := C.d_ge_two q.i
  rcases eq_or_lt_of_le hd with hd2 | hd2
  · have hd' : C.d q.i = 2 := by omega
    have hword : expectedWord C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k]) =
      relationClass C D (CoordinateModule.quarticUnit C D
        (WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2)) := by
      simpa [hd', WeakQuadruple.iijk] using expectedWord_quartic C D
        q.i q.i q.j q.k le_rfl q.2.1.le q.2.2
    rw [hword, hd']
    norm_num [binomZ]
  · have hd3 : 3 ≤ C.d q.i := by omega
    have hword : expectedWord C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k]) = 0 := by
      apply expectedWord_eq_zero_of_weight_ge_five C D
      simp [Certificate.weight, collectionLetterWeight]
      omega
    rw [hword]
    simp only [show 1 < C.d q.i - 1 by omega, if_true, ]
    abel

/-- H8--H9, first-position case with a genuinely later first outside
letter.  The exact F6 error is collected before the induction hypothesis is
used, and relation V performs the remaining cubic/quartic cancellation. -/
theorem psi_xFull_before_xx (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k])))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k])) :
    psi C D hclass
        (orderedWordI3 C D
          (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k])
          hweight) =
      expectedWord C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k]) := by
  classical
  let original : List (CollectionLetter C D) :=
    List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k]
  let source := firstXXErrorSource C D q
  have hij : (BasicLetter.x q.i : CollectionLetter C D) < .x q.j := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
    simpa using q.2.1
  have hik : (BasicLetter.x q.i : CollectionLetter C D) < .x q.k := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.1.trans_le q.2.2
  have hsourceLater : Certificate.AllWords (LaterThan (.x q.i)) source := by
    exact allWords_firstXXErrorSource_later C D hclass q
  have hsourceAtLeast : Certificate.AllWords (AtLeast (.x q.i)) source := by
    intro term hterm l hl
    exact (hsourceLater term hterm l hl).le
  have horiginalCount : original.count (.x q.i) = C.d q.i := by
    rw [show original =
      List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k] by rfl,
      List.count_append, List.count_replicate_self]
    have hsuffix :
        ([.x q.j, .x q.k] : List (CollectionLetter C D)).count (.x q.i) = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact hij.ne h
      · exact hik.ne h
    rw [hsuffix, add_zero]
  have hsourceCount : Certificate.AllWords (fun word =>
      word.count (.x q.i) < original.count (.x q.i)) source := by
    intro term hterm
    have hzero : term.2.count (.x q.i) = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (lt_irrefl (BasicLetter.x q.i : CollectionLetter C D))
        (hsourceLater term hterm (BasicLetter.x q.i) hl)
    rw [hzero, horiginalCount]
    have hd := C.d_ge_two q.i
    omega
  have horiginalEarlier : ∀ l < (.x q.i : CollectionLetter C D),
      original.count l = ([] : List (CollectionLetter C D)).count l := by
    intro l hli
    have hli' : l ≠ (.x q.i : CollectionLetter C D) := ne_of_lt hli
    have hlj : l ≠ (.x q.j : CollectionLetter C D) := by
      intro heq
      subst l
      exact (not_lt_of_ge hli.le) hij
    have hlk : l ≠ (.x q.k : CollectionLetter C D) := by
      intro heq
      subst l
      exact (not_lt_of_ge hli.le) hik
    simp only [List.count_nil]
    apply List.count_eq_zero.mpr
    intro hmem
    simp only [original, List.mem_append, List.mem_replicate,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · exact hli' h.2
    · exact hlj h
    · exact hlk h
  obtain ⟨error, herrorEval, herrorOrdered, herrorWeight,
      herrorSmaller⟩ :=
    exists_contextualCollectedCertificate_smaller C D hclass (.x q.i)
      [] original source 5 (by simp [OrderedWord])
      (by intro l hl; nomatch hl) hsourceAtLeast hsourceCount
      horiginalEarlier (minWeight_firstXXErrorSource C D hclass q)
  have herrorEval' : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l)) error =
      Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) source := by
    simpa using herrorEval
  have herrorWeight' : Certificate.MinWeight
      (collectionLetterWeight C D) 5 error := by
    simpa [Certificate.weight] using herrorWeight
  have herrorExpected : expectedCertificate C D error = 0 := by
    apply expectedCertificate_eq_zero_of_allWords C D
    intro term hterm
    apply expectedWord_eq_zero_of_weight_ge_five C D
    exact herrorWeight' term hterm
  let lower := Certificate.context
    ([] : List (CollectionLetter C D)) [.x q.j, .x q.k]
      (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))
  let cert := firstXXDisplayedCert C D q ++ error ++
    Certificate.scale (-1) lower
  have hordered : Certificate.AllWords OrderedWord cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨allWords_firstXXDisplayedCert_ordered C D hclass q,
      herrorOrdered⟩,
      by simpa [lower] using allWords_firstXXLower_ordered C D q⟩
  have hcertWeight : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    dsimp only [cert]
    change Certificate.AllWords (fun word =>
      3 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (firstXXDisplayedCert C D q ++ error ++ Certificate.scale (-1) lower)
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro term hterm
      exact (minWeight_firstXXDisplayedCert C D hclass q term hterm).trans'
        (by omega)
    · intro term hterm
      exact (herrorWeight' term hterm).trans' (by omega)
    · simpa [lower] using minWeight_firstXXLower C D q
  have hsuffix : AtLeast (.x q.i)
      ([.x q.j, .x q.k] : List (CollectionLetter C D)) := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hij.le
    · exact hik.le
  have hdisplaySmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) (firstXXDisplayedCert C D q) := by
    have h := allWords_later_smaller_fullPowerSuffix C D (.x q.i)
      [.x q.j, .x q.k] hsuffix (firstXXDisplayedCert C D q)
      (allWords_firstXXDisplayedCert_later C D hclass q)
    simpa [original, collectionLetterModulus] using h
  have hlowerSmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) lower := by
    simpa [original, lower] using allWords_firstXXLower_smaller C D q
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨hdisplaySmaller, herrorSmaller⟩, hlowerSmaller⟩
  have hdisplayError : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l))
        (firstXXDisplayedCert C D q ++ error) =
      delta G (C.x q.i ^ C.d q.i) * delta G (C.x q.j) *
        delta G (C.x q.k) := by
    rw [Certificate.eval_append, herrorEval', ← Certificate.eval_append]
    exact eval_firstXXDisplayed_add_error C D hclass q
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D original (by simpa [original] using hweight) := by
    apply Subtype.ext
    rw [coe_certificateI3, coe_orderedWordI3]
    dsimp only [cert]
    rw [Certificate.eval_append, hdisplayError, Certificate.eval_scale]
    dsimp only [lower]
    rw [Certificate.eval_context, eval_lowerBinomialCert]
    simp only [Certificate.evalWord_nil, one_mul]
    have hsuffixEval : Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) [.x q.j, .x q.k] =
        delta G (C.x q.j) * delta G (C.x q.k) := by
      simp [Certificate.evalWord, collectionLetterValue]
    rw [hsuffixEval]
    have horiginalEval : Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) original =
        delta G (C.x q.i) ^ C.d q.i *
          (delta G (C.x q.j) * delta G (C.x q.k)) := by
      dsimp only [original]
      rw [Certificate.evalWord_append]
      simp [Certificate.evalWord, collectionLetterValue]
    rw [horiginalEval]
    have hfull := delta_pow_eq_power_delta_sub_lower (C.x q.i)
      (by have hd := C.d_ge_two q.i; omega : 1 ≤ C.d q.i)
    rw [hfull]
    noncomm_ring
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D original) ih cert hordered hcertWeight hsmaller
  rw [harg] at hpsi
  rw [hpsi]
  simpa [cert, lower, original] using
    expectedCertificate_firstXXFullCert C D hclass q error herrorExpected

/-- In a two-X prefix, only the quadratic term of the nonlinear binomial
tail can still have weight four. -/
theorem expectedCertificate_context_xx_nonlinearLowerBinomial_x
    (i j k : Fin C.s) (hij : i ≤ j) (hjk : j ≤ k) (m : ℕ) :
    expectedCertificate C D
        (Certificate.context [.x i, .x j] []
          (nonlinearLowerBinomialCert (.x k) m)) =
      (if 0 < m - 2 then
        binomZ m 2 • relationClass C D
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.ijkk i j k hij hjk)) else 0) := by
  simp only [nonlinearLowerBinomialCert, Certificate.context, List.map_map,
    expectedCertificate]
  let f : ℕ → PresentationQuotient C D :=
    ((fun term : ℤ × List (CollectionLetter C D) =>
        term.1 • expectedWord C D term.2) ∘
      (fun term : ℤ × List (CollectionLetter C D) =>
        (term.1, [.x i, .x j] ++ term.2 ++ [])) ∘
      fun n => ((Nat.choose m (n + 2) : ℤ),
        List.replicate (n + 2) (.x k)))
  change (((Finset.range (m - 2)).toList.map f).sum) = _
  rw [Finset.sum_map_toList,
    sum_range_eq_first_two_of_tail_zero f (m - 2)]
  · have hf0 : f 0 = binomZ m 2 • relationClass C D
        (CoordinateModule.quarticUnit C D
          (WeakQuadruple.ijkk i j k hij hjk)) := by
      simp [f, binomZ, expectedWord_quartic, hij, hjk,
        WeakQuadruple.ijkk]
    have hf1 : f 1 = 0 := by
      dsimp [f]
      rw [expectedWord_eq_zero_of_weight_ge_five C D, smul_zero]
      simp [Certificate.weight, collectionLetterWeight]
    rw [hf0, hf1]
    simp
  · intro n hn
    dsimp [f]
    rw [expectedWord_eq_zero_of_weight_ge_five C D, smul_zero]
    simp [Certificate.weight, collectionLetterWeight]
    omega

/-- Relation VII is precisely the expected-coordinate cancellation for a
full X power following two strictly earlier X letters. -/
theorem expectedCertificate_context_xx_splitPowerReplacement_last
    (hclass : gamma G 5 = ⊥) (q : DoublePrimeTriple C.s) :
    expectedCertificate C D
        (Certificate.context [.x q.i, .x q.j] []
          (splitPowerReplacement C D (.x q.k))) =
      expectedWord C D
        ([.x q.i, .x q.j] ++ List.replicate (C.d q.k) (.x q.k)) := by
  rw [show Certificate.context [.x q.i, .x q.j] []
      (splitPowerReplacement C D (.x q.k)) =
        Certificate.context [.x q.i, .x q.j] []
            (higherPowerCert C D (.x q.k)) ++
          [(-(C.d q.k : ℤ), [.x q.i, .x q.j, .x q.k])] ++
          Certificate.scale (-1)
            (Certificate.context [.x q.i, .x q.j] []
              (nonlinearLowerBinomialCert (.x q.k) (C.d q.k))) by
    simp [splitPowerReplacement, Certificate.context, Certificate.scale,
      collectionLetterModulus]]
  rw [expectedCertificate_append, expectedCertificate_append,
    expectedCertificate_context_xx_higherPower_x C D hclass
      q.i q.j q.k q.2.1,
    expectedCertificate_scale,
    expectedCertificate_context_xx_nonlinearLowerBinomial_x C D
      q.i q.j q.k q.2.1 q.2.2.le (C.d q.k)]
  simp only [expectedCertificate_cons, expectedCertificate_nil, add_zero,
    expectedWord_cubic C D q.i q.j q.k q.2.1 q.2.2.le,
    neg_smul, relationClass]
  have hrel : relationClass C D (relationVII C D q) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relationSubmodule C D)).2
      (relationVII_mem_relationSubmodule C D q)
  simp only [relationVII, relationClass, map_sub, map_add, map_zsmul] at hrel
  have hd := C.d_ge_two q.k
  rcases eq_or_lt_of_le hd with hd2 | hd2
  · have hd' : C.d q.k = 2 := by omega
    have hword : expectedWord C D
        ([.x q.i, .x q.j] ++ List.replicate (C.d q.k) (.x q.k)) =
      relationClass C D (CoordinateModule.quarticUnit C D
        (WeakQuadruple.ijkk q.i q.j q.k q.2.1 q.2.2.le)) := by
      simpa [hd', WeakQuadruple.ijkk] using expectedWord_quartic C D
        q.i q.j q.k q.k q.2.1 q.2.2.le le_rfl
    rw [hword, hd']
    norm_num [hd', binomZ, relationClass] at hrel ⊢
    have hb := sub_eq_zero.mp hrel
    rw [← hb]
    abel
  · have hd3 : 3 ≤ C.d q.k := by omega
    have hword : expectedWord C D
        ([.x q.i, .x q.j] ++ List.replicate (C.d q.k) (.x q.k)) = 0 := by
      apply expectedWord_eq_zero_of_weight_ge_five C D
      simp [Certificate.weight, collectionLetterWeight]
      omega
    rw [hword]
    simp only [show 0 < C.d q.k - 2 by omega, if_true]
    have hb := sub_eq_zero.mp hrel
    rw [← hb]
    abel

/-- H8--H9, last-position case.  Here the generic contextual power
replacement is already ordered, so relation VII closes the recurrence
without an interchange error. -/
theorem psi_xFull_after_xx (hclass : gamma G 5 = ⊥)
    (q : DoublePrimeTriple C.s)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D
        ([.x q.i, .x q.j] ++ List.replicate (C.d q.k) (.x q.k))))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      ([.x q.i, .x q.j] ++ List.replicate (C.d q.k) (.x q.k))) :
    psi C D hclass
        (orderedWordI3 C D
          ([.x q.i, .x q.j] ++ List.replicate (C.d q.k) (.x q.k))
          hweight) =
      expectedWord C D
        ([.x q.i, .x q.j] ++ List.replicate (C.d q.k) (.x q.k)) := by
  classical
  let selected : CollectionLetter C D := .x q.k
  let before : List (CollectionLetter C D) := [.x q.i, .x q.j]
  let original : List (CollectionLetter C D) :=
    before ++ List.replicate (C.d q.k) selected
  let cert := Certificate.context before []
    (splitPowerReplacement C D selected)
  have hik : (BasicLetter.x q.i : CollectionLetter C D) < .x q.k := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.1.trans_lt q.2.2
  have hjk : (BasicLetter.x q.j : CollectionLetter C D) < .x q.k := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.2
  have hbeforeOrdered : OrderedWord before := by
    simp [before, OrderedWord]
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
    simpa using q.2.1
  have hbefore : EarlierThan C D selected before := by
    intro l hl
    simp only [before, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hik
    · exact hjk
  have hordered : Certificate.AllWords OrderedWord cert := by
    exact allWords_context_splitPowerReplacement_ordered C D hclass
      selected before hbeforeOrdered hbefore
  have hcertWeight : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    have hs := minWeight_splitPowerReplacement C D hclass selected
    have hc := Certificate.minWeight_context
      (collectionLetterWeight C D) before [] hs
    simpa [cert, before, selected, Certificate.weight,
      collectionLetterWeight] using hc
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) cert := by
    have hshape := allWords_splitPowerReplacement_shape C D hclass selected
    intro term hterm
    simp only [cert, Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil]
    simpa [original, selected, collectionLetterModulus] using
      context_powerReplacementShape_exponent_lt C D selected before source.2
        hbefore (hshape source hsource)
  have heval : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l)) cert =
      Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) original := by
    simp only [cert, Certificate.eval_context, Certificate.evalWord_nil,
      mul_one, eval_splitPowerReplacement C D hclass selected]
    simp [original, before, selected, Certificate.evalWord,
      collectionLetterValue]
    noncomm_ring
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D original (by simpa [original, before, selected]
        using hweight) := by
    apply Subtype.ext
    rw [coe_certificateI3, coe_orderedWordI3]
    exact heval
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D original) ih cert hordered hcertWeight hsmaller
  rw [harg] at hpsi
  rw [hpsi]
  simpa [cert, before, selected, original] using
    expectedCertificate_context_xx_splitPowerReplacement_last C D hclass q

noncomputable def middleXXDisplayedCert (q : PrimeTriple C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  Certificate.context [.x q.i, .x q.k] []
      (higherPowerCert C D (.x q.j)) ++
    Certificate.context [.x q.i] []
      (weakCommPowerCert C D q.j q.k q.2.2)

noncomputable def middleXXErrorSource (q : PrimeTriple C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  let A := higherPowerCert C D (.x q.j)
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.k])]
  let Q := weakCommPowerCert C D q.j q.k q.2.2
  Certificate.product A Q ++ Certificate.product K Q ++
    Certificate.product K (Certificate.product A Q)

theorem eval_middleXXDisplayed_add_error (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.eval (fun l => delta G (collectionLetterValue C D l))
        (middleXXDisplayedCert C D q ++
          Certificate.context [.x q.i] [] (middleXXErrorSource C D q)) =
      delta G (C.x q.i) * delta G (C.x q.j ^ C.d q.j) *
        delta G (C.x q.k) := by
  let value : CollectionLetter C D → ZG G :=
    fun l => delta G (collectionLetterValue C D l)
  let A := delta G (C.x q.j ^ C.d q.j)
  let K := delta G (C.x q.k)
  let Q := delta G (commR (C.x q.j ^ C.d q.j) (C.x q.k))
  have hA : Certificate.eval value (higherPowerCert C D (.x q.j)) = A :=
    eval_higherPowerCert C D hclass _
  have hQ : Certificate.eval value
      (weakCommPowerCert C D q.j q.k q.2.2) = Q :=
    eval_weakCommPowerCert C D hclass q.j q.k q.2.2
  have hK : Certificate.evalWord value [.x q.k] = K := by
    simp [value, K, collectionLetterValue]
  have hI : Certificate.evalWord value [.x q.i] = delta G (C.x q.i) := by
    simp [value, collectionLetterValue]
  have hIK : Certificate.evalWord value [.x q.i, .x q.k] =
      delta G (C.x q.i) * K := by
    simp [value, K, Certificate.evalWord, collectionLetterValue]
  have hKcert : Certificate.eval value
      ([(1, [.x q.k])] : Certificate.Cert (CollectionLetter C D)) = K := by
    simp [value, K, Certificate.eval, Certificate.evalWord,
      collectionLetterValue]
  have hinterchange := delta_interchange (G := G)
    (C.x q.j ^ C.d q.j) (C.x q.k)
  change Certificate.eval value
      (middleXXDisplayedCert C D q ++
        Certificate.context [.x q.i] [] (middleXXErrorSource C D q)) = _
  simp only [middleXXDisplayedCert, middleXXErrorSource,
    Certificate.eval_append, Certificate.eval_context,
    Certificate.evalWord_nil, Certificate.eval_product, mul_one,
    hA, hQ, hI, hIK, hKcert]
  change A * K = K * A + Q + A * Q + K * Q + K * A * Q at hinterchange
  change _ = delta G (C.x q.i) * A * K
  calc
    _ = delta G (C.x q.i) *
        (K * A + Q + A * Q + K * Q + K * A * Q) := by noncomm_ring
    _ = delta G (C.x q.i) * (A * K) := by rw [hinterchange]
    _ = delta G (C.x q.i) * A * K := by noncomm_ring

theorem minWeight_middleXXErrorSource (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 4
      (middleXXErrorSource C D q) := by
  let A := higherPowerCert C D (.x q.j)
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.k])]
  let Q := weakCommPowerCert C D q.j q.k q.2.2
  have hA2 : Certificate.MinWeight (collectionLetterWeight C D) 2 A := by
    simpa [A, collectionLetterWeight] using
      minWeight_higherPowerCert C D hclass (.x q.j)
  have hK1 : Certificate.MinWeight (collectionLetterWeight C D) 1 K := by
    simpa [K, collectionLetterWeight] using
      minWeight_singletonLetter C D (.x q.k)
  have hQ3 : Certificate.MinWeight (collectionLetterWeight C D) 3 Q := by
    exact minWeight_weakCommPowerCert C D hclass q.j q.k q.2.2
  have hAQ := Certificate.minWeight_product
    (collectionLetterWeight C D) hA2 hQ3
  have hKQ := Certificate.minWeight_product
    (collectionLetterWeight C D) hK1 hQ3
  have hKAQ := Certificate.minWeight_product
    (collectionLetterWeight C D) hK1 hAQ
  change Certificate.AllWords (fun word =>
    4 ≤ Certificate.weight (collectionLetterWeight C D) word)
    (Certificate.product A Q ++ Certificate.product K Q ++
      Certificate.product K (Certificate.product A Q))
  rw [Certificate.allWords_append, Certificate.allWords_append]
  refine ⟨⟨?_, hKQ⟩, ?_⟩
  · intro term hterm
    exact (hAQ term hterm).trans' (by omega)
  · intro term hterm
    exact (hKAQ term hterm).trans' (by omega)

theorem allWords_middleXXErrorSource_atLeast (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.AllWords (AtLeast (.x q.j))
      (middleXXErrorSource C D q) := by
  let A := higherPowerCert C D (.x q.j)
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.k])]
  let Q := weakCommPowerCert C D q.j q.k q.2.2
  have hA : Certificate.AllWords (fun word => ∀ l ∈ word,
      (.x q.j : CollectionLetter C D) ≤ l) A := by
    intro term hterm l hl
    exact (higherPowerCert_later C D hclass (.x q.j) term hterm l hl).le
  have hQ : Certificate.AllWords (fun word => ∀ l ∈ word,
      (.x q.j : CollectionLetter C D) ≤ l) Q := by
    intro term hterm l hl
    exact (allWords_weakCommPowerCert_later C D hclass
      q.j q.k q.2.2 term hterm l hl).le
  have hjk : (BasicLetter.x q.j : CollectionLetter C D) ≤ .x q.k := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.2
  have hK : Certificate.AllWords (fun word => ∀ l ∈ word,
      (.x q.j : CollectionLetter C D) ≤ l) K := by
    intro term hterm l hl
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst term
    have heq : l = (.x q.k : CollectionLetter C D) := by simpa using hl
    subst l
    exact hjk
  change Certificate.AllWords (AtLeast (.x q.j))
    (Certificate.product A Q ++ Certificate.product K Q ++
      Certificate.product K (Certificate.product A Q))
  rw [Certificate.allWords_append, Certificate.allWords_append]
  exact ⟨⟨allWords_product_letters hA hQ,
    allWords_product_letters hK hQ⟩,
    allWords_product_letters hK (allWords_product_letters hA hQ)⟩

theorem allWords_middleXXErrorSource_count (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.AllWords (fun word => word.count (.x q.j) ≤ 1)
      (middleXXErrorSource C D q) := by
  have hAt := allWords_middleXXErrorSource_atLeast C D hclass q
  let A := higherPowerCert C D (.x q.j)
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.k])]
  let Q := weakCommPowerCert C D q.j q.k q.2.2
  have hA0 : Certificate.AllWords (fun word => word.count (.x q.j) = 0) A := by
    intro term hterm
    rw [List.count_eq_zero]
    intro hl
    exact (lt_irrefl (BasicLetter.x q.j : CollectionLetter C D))
      (higherPowerCert_later C D hclass (.x q.j) term hterm
        (BasicLetter.x q.j) hl)
  have hQ0 : Certificate.AllWords (fun word => word.count (.x q.j) = 0) Q := by
    intro term hterm
    rw [List.count_eq_zero]
    intro hl
    exact (lt_irrefl (BasicLetter.x q.j : CollectionLetter C D))
      (allWords_weakCommPowerCert_later C D hclass q.j q.k q.2.2
        term hterm (BasicLetter.x q.j) hl)
  have hK1 : Certificate.AllWords (fun word => word.count (.x q.j) ≤ 1) K := by
    intro term hterm
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst term
    simpa using List.count_le_length
      (a := (BasicLetter.x q.j : CollectionLetter C D))
      (l := [(BasicLetter.x q.k : CollectionLetter C D)])
  have hprod0 : ∀ {left right : Certificate.Cert (CollectionLetter C D)},
      Certificate.AllWords (fun word => word.count (.x q.j) = 0) left →
      Certificate.AllWords (fun word => word.count (.x q.j) = 0) right →
      Certificate.AllWords (fun word => word.count (.x q.j) = 0)
        (Certificate.product left right) := by
    intro left right hl hr term hterm
    simp only [Certificate.product, List.mem_flatMap, List.mem_map] at hterm
    rcases hterm with ⟨a, ha, b, hb, rfl⟩
    simp [List.count_append, hl a ha, hr b hb]
  have hprodK : ∀ {right : Certificate.Cert (CollectionLetter C D)},
      Certificate.AllWords (fun word => word.count (.x q.j) = 0) right →
      Certificate.AllWords (fun word => word.count (.x q.j) ≤ 1)
        (Certificate.product K right) := by
    intro right hr term hterm
    simp only [Certificate.product, List.mem_flatMap, List.mem_map] at hterm
    rcases hterm with ⟨a, ha, b, hb, rfl⟩
    rw [List.count_append, hr b hb, add_zero]
    exact hK1 a ha
  change Certificate.AllWords (fun word => word.count (.x q.j) ≤ 1)
    (Certificate.product A Q ++ Certificate.product K Q ++
      Certificate.product K (Certificate.product A Q))
  rw [Certificate.allWords_append, Certificate.allWords_append]
  refine ⟨⟨?_, hprodK hQ0⟩, hprodK (hprod0 hA0 hQ0)⟩
  intro term hterm
  have hz := hprod0 hA0 hQ0 term hterm
  omega

/-- A reusable first-changed-coordinate argument for a replacement placed
after a fixed strictly earlier prefix. -/
theorem allWords_context_smaller_fullPower
    (selected : CollectionLetter C D)
    (before suffix : List (CollectionLetter C D))
    (source : Certificate.Cert (CollectionLetter C D))
    (hbefore : EarlierThan C D selected before)
    (hsuffix : AtLeast selected suffix)
    (hsource : Certificate.AllWords (AtLeast selected) source)
    (hcount : Certificate.AllWords (fun word =>
      word.count selected <
        collectionLetterModulus C D selected + suffix.count selected) source) :
    Certificate.AllWords (fun output =>
      CollectionExponentLT C D (wordExponent C D output)
        (wordExponent C D
          (before ++ List.replicate
            (collectionLetterModulus C D selected) selected ++ suffix)))
      (Certificate.context before [] source) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨sourceTerm, hsourceTerm, rfl⟩
  simp only [List.append_nil]
  apply collectionExponentLT_of_first_changed C D selected
  · intro l hls
    have hsourceZero : sourceTerm.2.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (hsource sourceTerm hsourceTerm l hl)) hls
    have hsuffixZero : suffix.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (hsuffix l hl)) hls
    have hne : selected ≠ l := ne_of_gt hls
    simp [wordExponent, List.count_append, hsourceZero, hsuffixZero,
      List.count_replicate, hne]
  · have hbeforeZero : before.count selected = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (lt_irrefl selected) (hbefore selected hl)
    simpa [wordExponent, List.count_append, hbeforeZero] using
      hcount sourceTerm hsourceTerm

theorem expectedCertificate_middleXXDisplayedCert
    (hclass : gamma G 5 = ⊥) (q : PrimeTriple C.s) :
    expectedCertificate C D (middleXXDisplayedCert C D q) =
      relationClass C D
        (Bxxy C D q.j
            (WeakPair.mk q.i q.k (q.2.1.le.trans q.2.2)) +
          alphaXZ C D q.j q.k q.i) := by
  rw [middleXXDisplayedCert, expectedCertificate_append,
    expectedCertificate_context_xx_higherPower_x C D hclass
      q.i q.k q.j (q.2.1.le.trans q.2.2),
    expectedCertificate_context_x_weakCommPowerCert C D hclass
      q.i q.j q.k q.2.2]
  simp only [relationClass, map_add]

theorem minWeight_middleXXDisplayedCert (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 4
      (middleXXDisplayedCert C D q) := by
  have hA := minWeight_higherPowerCert C D hclass (.x q.j)
  have hQ := minWeight_weakCommPowerCert C D hclass
    q.j q.k q.2.2
  have hActx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x q.i, .x q.k] [] hA
  have hQctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x q.i] [] hQ
  change Certificate.AllWords (fun word =>
    4 ≤ Certificate.weight (collectionLetterWeight C D) word)
    (Certificate.context [.x q.i, .x q.k] []
        (higherPowerCert C D (.x q.j)) ++
      Certificate.context [.x q.i] []
        (weakCommPowerCert C D q.j q.k q.2.2))
  rw [Certificate.allWords_append]
  constructor
  · simpa [Certificate.weight, collectionLetterWeight] using hActx
  · simpa [Certificate.weight, collectionLetterWeight] using hQctx

theorem allWords_middleXXDisplayedCert_ordered
    (hclass : gamma G 5 = ⊥) (q : PrimeTriple C.s) :
    Certificate.AllWords OrderedWord (middleXXDisplayedCert C D q) := by
  have hAord : Certificate.AllWords OrderedWord
      (higherPowerCert C D (.x q.j)) := by
    rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
    exact allWords_deltaProductCert_ordered C D _
      (collectionWord_ordered C D _)
  have hQord := allWords_weakCommPowerCert_ordered C D hclass
    q.j q.k q.2.2
  have hAletters := allWords_higherPower_x_letters_weight_ge_two
    C D hclass q.j
  have hQletters : Certificate.AllWords (fun word => ∀ l ∈ word,
      3 ≤ collectionLetterWeight C D l)
      (weakCommPowerCert C D q.j q.k q.2.2) := by
    rw [weakCommPowerCert]
    split_ifs with h
    · exact allWords_commPowerCert_letters_weight_ge_three C D hclass
        (StrictPair.mk q.j q.k h)
    · simp [Certificate.AllWords]
  have hik : (BasicLetter.x q.i : CollectionLetter C D) ≤ .x q.k := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.1.le.trans q.2.2
  have hActx := allWords_context_ordered C D [.x q.i, .x q.k]
    (higherPowerCert C D (.x q.j)) (by simpa [OrderedWord] using hik)
    hAord (by
      intro a ha term hterm b hb
      have hb2 := hAletters term hterm b hb
      apply (collectionLetter_lt_of_weight_lt C D ?_).le
      rcases List.mem_cons.mp ha with rfl | ha
      · change 1 < collectionLetterWeight C D b
        omega
      · have : a = (.x q.k : CollectionLetter C D) := by simpa using ha
        subst a
        change 1 < collectionLetterWeight C D b
        omega)
  have hQctx := allWords_context_ordered C D [.x q.i]
    (weakCommPowerCert C D q.j q.k q.2.2) (by simp [OrderedWord])
    hQord (by
      intro a ha term hterm b hb
      have hb3 := hQletters term hterm b hb
      have ha' : a = (.x q.i : CollectionLetter C D) := by simpa using ha
      subst a
      apply (collectionLetter_lt_of_weight_lt C D ?_).le
      change 1 < collectionLetterWeight C D b
      omega)
  rw [middleXXDisplayedCert, Certificate.allWords_append]
  exact ⟨hActx, hQctx⟩

theorem allWords_middleXXDisplayedCert_smaller
    (hclass : gamma G 5 = ⊥) (q : PrimeTriple C.s) :
    Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          ([.x q.i] ++ List.replicate (C.d q.j) (.x q.j) ++ [.x q.k])))
      (middleXXDisplayedCert C D q) := by
  let A := higherPowerCert C D (.x q.j)
  let Q := weakCommPowerCert C D q.j q.k q.2.2
  let tail := Certificate.context [.x q.k] [] A ++ Q
  have hdef : middleXXDisplayedCert C D q =
      Certificate.context [.x q.i] [] tail := by
    simp [middleXXDisplayedCert, tail, A, Q, Certificate.context]
  have hbefore : EarlierThan C D (.x q.j) [.x q.i] := by
    intro l hl
    have : l = (.x q.i : CollectionLetter C D) := by simpa using hl
    subst l
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
    simpa using q.2.1
  have hsuffix : AtLeast (.x q.j) ([.x q.k] : List (CollectionLetter C D)) := by
    intro l hl
    have : l = (.x q.k : CollectionLetter C D) := by simpa using hl
    subst l
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.2
  have htailAt : Certificate.AllWords (AtLeast (.x q.j)) tail := by
    dsimp only [tail]
    rw [Certificate.allWords_append]
    constructor
    · intro term hterm l hl
      simp only [Certificate.context, List.mem_map] at hterm
      rcases hterm with ⟨source, hsource, rfl⟩
      simp only [List.append_nil, List.mem_append, List.mem_singleton] at hl
      rcases hl with rfl | hl
      · exact hsuffix _ (by simp)
      · exact (higherPowerCert_later C D hclass (.x q.j)
          source hsource l hl).le
    · intro term hterm l hl
      exact (allWords_weakCommPowerCert_later C D hclass
        q.j q.k q.2.2 term hterm l hl).le
  have htailCount : Certificate.AllWords (fun word =>
      word.count (.x q.j) < C.d q.j +
        ([.x q.k] : List (CollectionLetter C D)).count (.x q.j)) tail := by
    intro term hterm
    have hd := C.d_ge_two q.j
    change term ∈ Certificate.context [.x q.k] [] A ++ Q at hterm
    rw [List.mem_append] at hterm
    rcases hterm with hterm | hterm
    · simp only [Certificate.context, List.mem_map] at hterm
      rcases hterm with ⟨source, hsource, rfl⟩
      simp only [List.append_nil, List.count_append]
      have hzero : source.2.count (.x q.j) = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (lt_irrefl (BasicLetter.x q.j : CollectionLetter C D))
          (higherPowerCert_later C D hclass (.x q.j)
            source hsource (BasicLetter.x q.j) hl)
      rw [hzero, add_zero]
      omega
    · have hzero : term.2.count (.x q.j) = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (lt_irrefl (BasicLetter.x q.j : CollectionLetter C D))
          (allWords_weakCommPowerCert_later C D hclass
            q.j q.k q.2.2 term hterm (BasicLetter.x q.j) hl)
      rw [hzero]
      omega
  rw [hdef]
  simpa [collectionLetterModulus] using
    allWords_context_smaller_fullPower C D (.x q.j) [.x q.i] [.x q.k]
      tail hbefore hsuffix htailAt htailCount

theorem allWords_middleXXLower_ordered (q : PrimeTriple C.s) :
    Certificate.AllWords OrderedWord
      (Certificate.context [.x q.i] [.x q.k]
        (lowerBinomialCert (.x q.j : CollectionLetter C D) (C.d q.j))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [lowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨n, _hn, rfl⟩
  change ([BasicLetter.x q.i] ++
    List.replicate (n + 1) (BasicLetter.x q.j) ++
    [(BasicLetter.x q.k : CollectionLetter C D)]).Pairwise
      (fun a b => a ≤ b)
  rw [List.pairwise_append]
  refine ⟨?_, by simp [], ?_⟩
  · rw [List.pairwise_append]
    refine ⟨by simp [],
      List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro a ha b hb
    have hai : a = (.x q.i : CollectionLetter C D) := by simpa using ha
    have hbj : b = (.x q.j : CollectionLetter C D) := by simpa using hb
    subst a
    subst b
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
    simpa using q.2.1.le
  · intro a ha b hb
    have hbk : b = (.x q.k : CollectionLetter C D) := by simpa using hb
    subst b
    simp only [List.mem_append, List.mem_singleton,
      List.mem_replicate] at ha
    rcases ha with rfl | ha
    · change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
      simpa using q.2.1.le.trans q.2.2
    · have haj : a = (.x q.j : CollectionLetter C D) := ha.2
      subst a
      change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
      simpa using q.2.2

theorem minWeight_middleXXLower (q : PrimeTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 3
      (Certificate.context [.x q.i] [.x q.k]
        (lowerBinomialCert (.x q.j : CollectionLetter C D) (C.d q.j))) := by
  have hbase := minWeight_lowerBinomialCert
    (collectionLetterWeight C D) (.x q.j) (C.d q.j)
  have hctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x q.i] [.x q.k] hbase
  simpa [Certificate.weight, collectionLetterWeight] using hctx

theorem allWords_middleXXLower_smaller (q : PrimeTriple C.s) :
    Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          ([.x q.i] ++ List.replicate (C.d q.j) (.x q.j) ++ [.x q.k])))
      (Certificate.context [.x q.i] [.x q.k]
        (lowerBinomialCert (.x q.j : CollectionLetter C D) (C.d q.j))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [lowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨n, hn, rfl⟩
  apply collectionExponentLT_of_first_changed C D (.x q.j)
  · intro l hlj
    have hnej : (.x q.j : CollectionLetter C D) ≠ l := ne_of_gt hlj
    have hnek : l ≠ (.x q.k : CollectionLetter C D) := by
      intro heq
      subst l
      have hjk : (BasicLetter.x q.j : CollectionLetter C D) ≤ .x q.k := by
        change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
          (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
        simpa using q.2.2
      exact (not_lt_of_ge hjk) hlj
    have hrepn : (List.replicate (n + 1)
        (BasicLetter.x q.j : CollectionLetter C D)).count l = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      exact hnej (List.eq_of_mem_replicate hmem).symm
    have hrepd : (List.replicate (C.d q.j)
        (BasicLetter.x q.j : CollectionLetter C D)).count l = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      exact hnej (List.eq_of_mem_replicate hmem).symm
    have hsuffix : ([(BasicLetter.x q.k : CollectionLetter C D)]).count l = 0 := by
      apply List.count_eq_zero.mpr
      simpa using hnek
    simp only [wordExponent, List.count_cons, List.count_append,
      hrepn, hrepd, hsuffix, add_zero]
  · have hnei : (.x q.j : CollectionLetter C D) ≠ .x q.i := by
      intro heq
      exact q.2.1.ne (BasicLetter.x.inj heq.symm)
    have hnlt : n + 1 < C.d q.j := by
      have hn' : n < C.d q.j - 1 := by simpa using hn
      have hd := C.d_ge_two q.j
      omega
    have hleft :
        ([(BasicLetter.x q.i : CollectionLetter C D)] ++
          List.replicate (n + 1) (BasicLetter.x q.j) ++
          [(BasicLetter.x q.k : CollectionLetter C D)]).count
            (BasicLetter.x q.j) =
          n + 1 + ([.x q.k] : List (CollectionLetter C D)).count (.x q.j) := by
      simp [List.count_append, hnei.symm]
    have hright :
        ([(BasicLetter.x q.i : CollectionLetter C D)] ++
          List.replicate (C.d q.j) (BasicLetter.x q.j) ++
          [(BasicLetter.x q.k : CollectionLetter C D)]).count
            (BasicLetter.x q.j) =
          C.d q.j + ([.x q.k] : List (CollectionLetter C D)).count (.x q.j) := by
      simp [List.count_append, hnei.symm]
    simp only [wordExponent]
    rw [hleft, hright]
    exact Nat.add_lt_add_right hnlt _

theorem expectedCertificate_middleXXLower (q : PrimeTriple C.s) :
    expectedCertificate C D
        (Certificate.context [.x q.i] [.x q.k]
          (lowerBinomialCert (.x q.j : CollectionLetter C D) (C.d q.j))) =
      (C.d q.j : ℤ) • relationClass C D
          (CoordinateModule.cubicUnit C D
            (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2)) +
        (if 1 < C.d q.j - 1 then
          binomZ (C.d q.j) 2 • relationClass C D
            (CoordinateModule.quarticUnit C D
              (WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2))
        else 0) := by
  simp only [lowerBinomialCert, Certificate.context, List.map_map,
    expectedCertificate]
  let f : ℕ → PresentationQuotient C D :=
    ((fun term : ℤ × List (CollectionLetter C D) =>
        term.1 • expectedWord C D term.2) ∘
      (fun term : ℤ × List (CollectionLetter C D) =>
        (term.1, [.x q.i] ++ term.2 ++ [.x q.k])) ∘
      fun n => ((Nat.choose (C.d q.j) (n + 1) : ℤ),
        List.replicate (n + 1) (.x q.j)))
  change (((Finset.range (C.d q.j - 1)).toList.map f).sum) = _
  rw [Finset.sum_map_toList,
    sum_range_eq_first_two_of_tail_zero f (C.d q.j - 1)]
  · have hf0 : f 0 = (C.d q.j : ℤ) • relationClass C D
        (CoordinateModule.cubicUnit C D
          (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2)) := by
      dsimp [f]
      simp only [Nat.choose_one_right, 
        ]
      rw [expectedWord_cubic C D q.i q.j q.k q.2.1.le q.2.2]
    have hf1 : f 1 = binomZ (C.d q.j) 2 • relationClass C D
        (CoordinateModule.quarticUnit C D
          (WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2)) := by
      dsimp [f]
      rw [expectedWord_quartic C D q.i q.j q.j q.k q.2.1.le
        le_rfl q.2.2]
      rfl
    rw [hf0, hf1]
    have hd := C.d_ge_two q.j
    simp [show 0 < C.d q.j - 1 by omega]
  · intro n hn
    dsimp [f]
    rw [expectedWord_eq_zero_of_weight_ge_five C D, smul_zero]
    simp [Certificate.weight, collectionLetterWeight]
    omega

theorem expectedCertificate_middleXXDisplayed_eq_relationLeft
    (hclass : gamma G 5 = ⊥) (q : PrimeTriple C.s) :
    expectedCertificate C D (middleXXDisplayedCert C D q) =
      (C.d q.j : ℤ) • relationClass C D
          (CoordinateModule.cubicUnit C D
            (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2)) +
        binomZ (C.d q.j) 2 • relationClass C D
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2)) := by
  have hrel : relationClass C D (relationVI C D q) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relationSubmodule C D)).2
      (relationVI_mem_relationSubmodule C D q)
  simp only [relationVI, relationClass, map_sub, map_add, map_zsmul] at hrel
  rw [expectedCertificate_middleXXDisplayedCert C D hclass q]
  simp only [relationClass, map_add]
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    _ = (C.d q.j : ℤ) • (relationSubmodule C D).mkQ
            (CoordinateModule.cubicUnit C D
              (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2)) +
          binomZ (C.d q.j) 2 • (relationSubmodule C D).mkQ
            (CoordinateModule.quarticUnit C D
              (WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2)) -
        (relationSubmodule C D).mkQ
          (Bxxy C D q.j
            (WeakPair.mk q.i q.k (q.2.1.le.trans q.2.2))) -
        (relationSubmodule C D).mkQ (alphaXZ C D q.j q.k q.i) := by abel
    _ = 0 := hrel

theorem expectedCertificate_middleXXFullCert
    (hclass : gamma G 5 = ⊥) (q : PrimeTriple C.s)
    (error : Certificate.Cert (CollectionLetter C D))
    (herror : expectedCertificate C D error = 0) :
    expectedCertificate C D
        (middleXXDisplayedCert C D q ++ error ++ Certificate.scale (-1)
          (Certificate.context [.x q.i] [.x q.k]
            (lowerBinomialCert (.x q.j) (C.d q.j)))) =
      expectedWord C D
        ([.x q.i] ++ List.replicate (C.d q.j) (.x q.j) ++ [.x q.k]) := by
  rw [expectedCertificate_append, expectedCertificate_append,
    expectedCertificate_middleXXDisplayed_eq_relationLeft C D hclass q,
    herror, expectedCertificate_scale, expectedCertificate_middleXXLower C D q]
  simp only [add_zero, neg_smul]
  have hd := C.d_ge_two q.j
  rcases eq_or_lt_of_le hd with hd2 | hd2
  · have hd' : C.d q.j = 2 := by omega
    have hword : expectedWord C D
        ([.x q.i] ++ List.replicate (C.d q.j) (.x q.j) ++ [.x q.k]) =
      relationClass C D (CoordinateModule.quarticUnit C D
        (WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2)) := by
      simpa [hd', WeakQuadruple.ijjk] using expectedWord_quartic C D
        q.i q.j q.j q.k q.2.1.le le_rfl q.2.2
    rw [hword, hd']
    norm_num [binomZ]
  · have hd3 : 3 ≤ C.d q.j := by omega
    have hword : expectedWord C D
        ([.x q.i] ++ List.replicate (C.d q.j) (.x q.j) ++ [.x q.k]) = 0 := by
      apply expectedWord_eq_zero_of_weight_ge_five C D
      simp [Certificate.weight, collectionLetterWeight]
      omega
    rw [hword]
    simp only [show 1 < C.d q.j - 1 by omega, if_true, ]
    abel

/-- H8--H9, middle-position case, including the coincident middle/last
index allowed by `PrimeTriple`. -/
theorem psi_xFull_between_xx (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D
        ([.x q.i] ++ List.replicate (C.d q.j) (.x q.j) ++ [.x q.k])))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      ([.x q.i] ++ List.replicate (C.d q.j) (.x q.j) ++ [.x q.k])) :
    psi C D hclass
        (orderedWordI3 C D
          ([.x q.i] ++ List.replicate (C.d q.j) (.x q.j) ++ [.x q.k])
          hweight) =
      expectedWord C D
        ([.x q.i] ++ List.replicate (C.d q.j) (.x q.j) ++ [.x q.k]) := by
  classical
  let before : List (CollectionLetter C D) := [.x q.i]
  let suffix : List (CollectionLetter C D) := [.x q.k]
  let original : List (CollectionLetter C D) :=
    before ++ List.replicate (C.d q.j) (.x q.j) ++ suffix
  let source := middleXXErrorSource C D q
  have hij : (BasicLetter.x q.i : CollectionLetter C D) < .x q.j := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val <
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
    simpa using q.2.1
  have hjk : (BasicLetter.x q.j : CollectionLetter C D) ≤ .x q.k := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.2
  have hbefore : EarlierThan C D (.x q.j) before := by
    intro l hl
    have : l = (.x q.i : CollectionLetter C D) := by
      simpa [before] using hl
    subst l
    exact hij
  have hsuffix : AtLeast (.x q.j) suffix := by
    intro l hl
    have : l = (.x q.k : CollectionLetter C D) := by
      simpa [suffix] using hl
    subst l
    exact hjk
  have hsourceAt : Certificate.AllWords (AtLeast (.x q.j)) source := by
    exact allWords_middleXXErrorSource_atLeast C D hclass q
  have horiginalCount : original.count (.x q.j) =
      C.d q.j + suffix.count (.x q.j) := by
    have hji : (.x q.j : CollectionLetter C D) ≠ .x q.i := hij.ne'
    simp [original, before, List.count_append, hji.symm]
  have hsourceCount : Certificate.AllWords (fun word =>
      word.count (.x q.j) < original.count (.x q.j)) source := by
    intro term hterm
    have hc := allWords_middleXXErrorSource_count C D hclass q term hterm
    rw [horiginalCount]
    have hd := C.d_ge_two q.j
    omega
  have horiginalEarlier : ∀ l < (.x q.j : CollectionLetter C D),
      original.count l = before.count l := by
    intro l hlj
    have hselected : (.x q.j : CollectionLetter C D) ≠ l := ne_of_gt hlj
    have hsuffixZero : suffix.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (hsuffix l hl)) hlj
    have hrepZero : (List.replicate (C.d q.j)
        (BasicLetter.x q.j : CollectionLetter C D)).count l = 0 := by
      apply List.count_eq_zero.mpr
      intro hl
      exact hselected (List.eq_of_mem_replicate hl).symm
    simp only [original, List.count_append, hrepZero, hsuffixZero,
      add_zero]
  obtain ⟨error, herrorEval, herrorOrdered, herrorWeight,
      herrorSmaller⟩ :=
    exists_contextualCollectedCertificate_smaller C D hclass (.x q.j)
      before original source 4 (by simp [before, OrderedWord])
      hbefore hsourceAt hsourceCount horiginalEarlier
      (minWeight_middleXXErrorSource C D hclass q)
  have herrorWeight' : Certificate.MinWeight
      (collectionLetterWeight C D) 5 error := by
    simpa [before, Certificate.weight, collectionLetterWeight] using
      herrorWeight
  have herrorExpected : expectedCertificate C D error = 0 := by
    apply expectedCertificate_eq_zero_of_allWords C D
    intro term hterm
    apply expectedWord_eq_zero_of_weight_ge_five C D
    exact herrorWeight' term hterm
  let lower := Certificate.context before suffix
    (lowerBinomialCert (.x q.j : CollectionLetter C D) (C.d q.j))
  let cert := middleXXDisplayedCert C D q ++ error ++
    Certificate.scale (-1) lower
  have hordered : Certificate.AllWords OrderedWord cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨allWords_middleXXDisplayedCert_ordered C D hclass q,
      herrorOrdered⟩,
      by simpa [lower, before, suffix] using
        allWords_middleXXLower_ordered C D q⟩
  have hcertWeight : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    dsimp only [cert]
    change Certificate.AllWords (fun word =>
      3 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (middleXXDisplayedCert C D q ++ error ++ Certificate.scale (-1) lower)
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro term hterm
      exact (minWeight_middleXXDisplayedCert C D hclass q term hterm).trans'
        (by omega)
    · intro term hterm
      exact (herrorWeight' term hterm).trans' (by omega)
    · simpa [lower, before, suffix] using minWeight_middleXXLower C D q
  have hdisplaySmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) (middleXXDisplayedCert C D q) := by
    simpa [original, before, suffix] using
      allWords_middleXXDisplayedCert_smaller C D hclass q
  have hlowerSmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) lower := by
    simpa [original, before, suffix, lower] using
      allWords_middleXXLower_smaller C D q
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨hdisplaySmaller, herrorSmaller⟩, hlowerSmaller⟩
  have hdisplayError : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l))
        (middleXXDisplayedCert C D q ++ error) =
      delta G (C.x q.i) * delta G (C.x q.j ^ C.d q.j) *
        delta G (C.x q.k) := by
    rw [Certificate.eval_append, herrorEval]
    have hctx : Certificate.eval
        (fun l => delta G (collectionLetterValue C D l))
          (Certificate.context before [] source) =
        Certificate.evalWord
            (fun l => delta G (collectionLetterValue C D l)) before *
          Certificate.eval
            (fun l => delta G (collectionLetterValue C D l)) source := by
      simp [Certificate.eval_context]
    rw [← hctx, ← Certificate.eval_append]
    simpa [before] using eval_middleXXDisplayed_add_error C D hclass q
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D original (by simpa [original, before, suffix]
        using hweight) := by
    apply Subtype.ext
    rw [coe_certificateI3, coe_orderedWordI3]
    dsimp only [cert]
    rw [Certificate.eval_append, hdisplayError, Certificate.eval_scale]
    dsimp only [lower]
    rw [Certificate.eval_context, eval_lowerBinomialCert]
    have hbeforeEval : Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) before =
        delta G (C.x q.i) := by
      simp [before, Certificate.evalWord, collectionLetterValue]
    have hsuffixEval : Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) suffix =
        delta G (C.x q.k) := by
      simp [suffix, Certificate.evalWord, collectionLetterValue]
    rw [hbeforeEval, hsuffixEval]
    have horiginalEval : Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) original =
        delta G (C.x q.i) * delta G (C.x q.j) ^ C.d q.j *
          delta G (C.x q.k) := by
      simp [original, before, suffix, Certificate.evalWord,
        collectionLetterValue]
      noncomm_ring
    rw [horiginalEval]
    have hfull := delta_pow_eq_power_delta_sub_lower (C.x q.j)
      (by have hd := C.d_ge_two q.j; omega : 1 ≤ C.d q.j)
    rw [hfull]
    noncomm_ring
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D original) ih cert hordered hcertWeight hsmaller
  rw [harg] at hpsi
  rw [hpsi]
  simpa [cert, lower, original, before, suffix] using
    expectedCertificate_middleXXFullCert C D hclass q error herrorExpected

theorem allWords_product_count_le (selected : CollectionLetter C D)
    {left right : Certificate.Cert (CollectionLetter C D)} {m n : ℕ}
    (hleft : Certificate.AllWords (fun word => word.count selected ≤ m) left)
    (hright : Certificate.AllWords (fun word => word.count selected ≤ n) right) :
    Certificate.AllWords (fun word => word.count selected ≤ m + n)
      (Certificate.product left right) := by
  intro term hterm
  simp only [Certificate.product, List.mem_flatMap, List.mem_map] at hterm
  rcases hterm with ⟨a, ha, b, hb, rfl⟩
  simp only [List.count_append]
  exact Nat.add_le_add (hleft a ha) (hright b hb)

theorem allWords_nonemptyUnitProductCert_cons_count_le
    (selected : CollectionLetter C D)
    (head : Certificate.Cert (CollectionLetter C D))
    (tail : List (Certificate.Cert (CollectionLetter C D))) (m n : ℕ)
    (hhead : Certificate.AllWords (fun word => word.count selected ≤ m) head)
    (htail : Certificate.AllWords (fun word => word.count selected ≤ n)
      (nonemptyUnitProductCert tail)) :
    Certificate.AllWords (fun word => word.count selected ≤ m + n)
      (nonemptyUnitProductCert (head :: tail)) := by
  rw [nonemptyUnitProductCert, Certificate.allWords_append,
    Certificate.allWords_append]
  refine ⟨⟨?_, ?_⟩, allWords_product_count_le C D selected hhead htail⟩
  · intro term hterm
    exact (hhead term hterm).trans (Nat.le_add_right m n)
  · intro term hterm
    exact (htail term hterm).trans (Nat.le_add_left n m)

noncomputable def weakFirstXXDisplayedCert (q : WeakTriple C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  Certificate.context [.x q.j, .x q.k] []
      (higherPowerCert C D (.x q.i)) ++
    Certificate.context [.x q.j] []
      (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)) ++
    Certificate.context [.x q.k] []
      (weakCommPowerCert C D q.i q.j q.2.1) ++
    weakTriplePowerCert C D q

noncomputable def weakFirstXXErrorSource (q : WeakTriple C.s) :
    Certificate.Cert (CollectionLetter C D) :=
  twoInterchangeErrorCert C D (higherPowerCert C D (.x q.i))
    (.x q.j) (.x q.k)
    (weakCommPowerCert C D q.i q.j q.2.1)
    (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2))
    (weakTriplePowerCert C D q)

theorem eval_weakFirstXXDisplayed_add_error (hclass : gamma G 5 = ⊥)
    (q : WeakTriple C.s) :
    Certificate.eval (fun l => delta G (collectionLetterValue C D l))
        (weakFirstXXDisplayedCert C D q ++ weakFirstXXErrorSource C D q) =
      delta G (C.x q.i ^ C.d q.i) * delta G (C.x q.j) *
        delta G (C.x q.k) := by
  let value : CollectionLetter C D → ZG G :=
    fun l => delta G (collectionLetterValue C D l)
  let A := delta G (C.x q.i ^ C.d q.i)
  let B := delta G (C.x q.j)
  let K := delta G (C.x q.k)
  let Q := delta G (commR (C.x q.i ^ C.d q.i) (C.x q.j))
  let R := delta G (commR (C.x q.i ^ C.d q.i) (C.x q.k))
  let T := delta G (triplePowerCommutator C q : G)
  have hA : Certificate.eval value (higherPowerCert C D (.x q.i)) = A :=
    eval_higherPowerCert C D hclass _
  have hQ : Certificate.eval value
      (weakCommPowerCert C D q.i q.j q.2.1) = Q :=
    eval_weakCommPowerCert C D hclass q.i q.j q.2.1
  have hR : Certificate.eval value
      (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)) = R :=
    eval_weakCommPowerCert C D hclass q.i q.k (q.2.1.trans q.2.2)
  have hT : Certificate.eval value (weakTriplePowerCert C D q) = T :=
    eval_weakTriplePowerCert C D q
  have hB : Certificate.evalWord value [.x q.j] = B := by
    simp [value, B, collectionLetterValue]
  have hK : Certificate.evalWord value [.x q.k] = K := by
    simp [value, K, collectionLetterValue]
  have hBK : Certificate.evalWord value [.x q.j, .x q.k] = B * K := by
    simp [value, B, K, collectionLetterValue]
  have hdelta := delta_two_interchange (G := G)
    (C.x q.i ^ C.d q.i) (C.x q.j) (C.x q.k)
  change Certificate.eval value
      (weakFirstXXDisplayedCert C D q ++ weakFirstXXErrorSource C D q) =
    A * B * K
  simp only [weakFirstXXDisplayedCert, weakFirstXXErrorSource,
    Certificate.eval_append, Certificate.eval_context,
    Certificate.evalWord_nil, mul_one, hA, hQ, hR, hT, hB, hK, hBK,
    eval_twoInterchangeErrorCert]
  exact hdelta.symm

theorem expectedCertificate_weakFirstXXDisplayedCert
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s) :
    expectedCertificate C D (weakFirstXXDisplayedCert C D q) =
      relationClass C D
        (Bxxy C D q.i (WeakPair.mk q.j q.k q.2.2) +
          alphaXZ C D q.i q.k q.j +
          alphaXZ C D q.i q.j q.k +
          CoordinateModule.centralElement C D
            (triplePowerCommutator C q)) := by
  rw [weakFirstXXDisplayedCert, expectedCertificate_append,
    expectedCertificate_append, expectedCertificate_append,
    expectedCertificate_context_xx_higherPower_x C D hclass
      q.j q.k q.i q.2.2,
    expectedCertificate_context_x_weakCommPowerCert C D hclass
      q.j q.i q.k (q.2.1.trans q.2.2),
    expectedCertificate_context_x_weakCommPowerCert C D hclass
      q.k q.i q.j q.2.1,
    expectedCertificate_weakTriplePowerCert C D q]
  simp only [relationClass, map_add]

theorem minWeight_weakFirstXXErrorSource (hclass : gamma G 5 = ⊥)
    (q : WeakTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 5
      (weakFirstXXErrorSource C D q) := by
  let A := higherPowerCert C D (.x q.i)
  let B : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.j])]
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.k])]
  let Q := weakCommPowerCert C D q.i q.j q.2.1
  let R := weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)
  let T := weakTriplePowerCert C D q
  let middleR := K ++ A ++ Certificate.product K A
  let middleQ := B ++ A ++ Certificate.product B A
  have hA2 : Certificate.MinWeight (collectionLetterWeight C D) 2 A := by
    simpa [A, collectionLetterWeight] using
      minWeight_higherPowerCert C D hclass (.x q.i)
  have hA1 : Certificate.MinWeight (collectionLetterWeight C D) 1 A := by
    intro term hterm
    exact (hA2 term hterm).trans' (by omega)
  have hB1 : Certificate.MinWeight (collectionLetterWeight C D) 1 B := by
    simpa [B, collectionLetterWeight] using
      minWeight_singletonLetter C D (.x q.j)
  have hK1 : Certificate.MinWeight (collectionLetterWeight C D) 1 K := by
    simpa [K, collectionLetterWeight] using
      minWeight_singletonLetter C D (.x q.k)
  have hQ3 := minWeight_weakCommPowerCert C D hclass q.i q.j q.2.1
  have hR3 := minWeight_weakCommPowerCert C D hclass q.i q.k
    (q.2.1.trans q.2.2)
  have hT4 := minWeight_weakTriplePowerCert C D q
  have hmiddleR : Certificate.MinWeight
      (collectionLetterWeight C D) 1 middleR := by
    dsimp only [middleR]
    change Certificate.AllWords (fun word =>
      1 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (K ++ A ++ Certificate.product K A)
    rw [Certificate.allWords_append, Certificate.allWords_append]
    refine ⟨⟨hK1, hA1⟩, ?_⟩
    intro term hterm
    exact (Certificate.minWeight_product (collectionLetterWeight C D)
      hK1 hA1 term hterm).trans' (by omega)
  have hmiddleQ : Certificate.MinWeight
      (collectionLetterWeight C D) 1 middleQ := by
    dsimp only [middleQ]
    change Certificate.AllWords (fun word =>
      1 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (B ++ A ++ Certificate.product B A)
    rw [Certificate.allWords_append, Certificate.allWords_append]
    refine ⟨⟨hB1, hA1⟩, ?_⟩
    intro term hterm
    exact (Certificate.minWeight_product (collectionLetterWeight C D)
      hB1 hA1 term hterm).trans' (by omega)
  have hfirst := Certificate.minWeight_product
    (collectionLetterWeight C D) hB1
      (Certificate.minWeight_product (collectionLetterWeight C D)
        hmiddleR hR3)
  have hsecond := Certificate.minWeight_product
    (collectionLetterWeight C D) hmiddleQ
      (Certificate.minWeight_product (collectionLetterWeight C D) hK1 hQ3)
  have hunits : Certificate.MinWeight (collectionLetterWeight C D) 1
      (nonemptyUnitProductCert [B, A, K, Q]) := by
    apply minWeight_nonemptyUnitProductCert
    intro cert hcert
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcert
    rcases hcert with rfl | rfl | rfl | rfl
    · exact hB1
    · exact hA1
    · exact hK1
    · intro term hterm
      exact (hQ3 term hterm).trans' (by omega)
  have hthird := Certificate.minWeight_product
    (collectionLetterWeight C D) hunits hT4
  change Certificate.AllWords (fun word =>
    5 ≤ Certificate.weight (collectionLetterWeight C D) word)
    (Certificate.product B (Certificate.product middleR R) ++
      Certificate.product middleQ (Certificate.product K Q) ++
      Certificate.product (nonemptyUnitProductCert [B, A, K, Q]) T)
  rw [Certificate.allWords_append, Certificate.allWords_append]
  exact ⟨⟨by simpa using hfirst, by simpa using hsecond⟩,
    by simpa using hthird⟩

theorem allWords_weakFirstXXErrorSource_atLeast
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s) :
    Certificate.AllWords (AtLeast (.x q.i))
      (weakFirstXXErrorSource C D q) := by
  let A := higherPowerCert C D (.x q.i)
  let B : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.j])]
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.k])]
  let Q := weakCommPowerCert C D q.i q.j q.2.1
  let R := weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)
  let T := weakTriplePowerCert C D q
  let middleR := K ++ A ++ Certificate.product K A
  let middleQ := B ++ A ++ Certificate.product B A
  have hA : Certificate.AllWords (AtLeast (.x q.i)) A := by
    intro term hterm l hl
    exact (higherPowerCert_later C D hclass (.x q.i) term hterm l hl).le
  have hQ : Certificate.AllWords (AtLeast (.x q.i)) Q := by
    intro term hterm l hl
    exact (allWords_weakCommPowerCert_later C D hclass q.i q.j q.2.1
      term hterm l hl).le
  have hR : Certificate.AllWords (AtLeast (.x q.i)) R := by
    intro term hterm l hl
    exact (allWords_weakCommPowerCert_later C D hclass q.i q.k
      (q.2.1.trans q.2.2) term hterm l hl).le
  have hT : Certificate.AllWords (AtLeast (.x q.i)) T := by
    intro term hterm l hl
    exact (allWords_weakTriplePowerCert_later C D q term hterm l hl).le
  have hB : Certificate.AllWords (AtLeast (.x q.i)) B := by
    intro term hterm l hl
    simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst term
    have : l = (.x q.j : CollectionLetter C D) := by simpa using hl
    subst l
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
    simpa using q.2.1
  have hK : Certificate.AllWords (AtLeast (.x q.i)) K := by
    intro term hterm l hl
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst term
    have : l = (.x q.k : CollectionLetter C D) := by simpa using hl
    subst l
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.1.trans q.2.2
  have hmiddleR : Certificate.AllWords (AtLeast (.x q.i)) middleR := by
    dsimp only [middleR]
    rw [Certificate.allWords_append, Certificate.allWords_append]
    exact ⟨⟨hK, hA⟩, allWords_product_letters hK hA⟩
  have hmiddleQ : Certificate.AllWords (AtLeast (.x q.i)) middleQ := by
    dsimp only [middleQ]
    rw [Certificate.allWords_append, Certificate.allWords_append]
    exact ⟨⟨hB, hA⟩, allWords_product_letters hB hA⟩
  have hunits : Certificate.AllWords (AtLeast (.x q.i))
      (nonemptyUnitProductCert [B, A, K, Q]) := by
    apply allWords_nonemptyUnitProductCert_letters
    intro cert hcert
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcert
    rcases hcert with rfl | rfl | rfl | rfl
    · exact hB
    · exact hA
    · exact hK
    · exact hQ
  change Certificate.AllWords (AtLeast (.x q.i))
    (Certificate.product B (Certificate.product middleR R) ++
      Certificate.product middleQ (Certificate.product K Q) ++
      Certificate.product (nonemptyUnitProductCert [B, A, K, Q]) T)
  rw [Certificate.allWords_append, Certificate.allWords_append]
  exact ⟨⟨allWords_product_letters hB
      (allWords_product_letters hmiddleR hR),
    allWords_product_letters hmiddleQ (allWords_product_letters hK hQ)⟩,
    allWords_product_letters hunits hT⟩

theorem allWords_weakFirstXXErrorSource_count
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s) :
    Certificate.AllWords (fun word => word.count (.x q.i) ≤ 2)
      (weakFirstXXErrorSource C D q) := by
  let A := higherPowerCert C D (.x q.i)
  let B : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.j])]
  let K : Certificate.Cert (CollectionLetter C D) := [(1, [.x q.k])]
  let Q := weakCommPowerCert C D q.i q.j q.2.1
  let R := weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)
  let T := weakTriplePowerCert C D q
  let middleR := K ++ A ++ Certificate.product K A
  let middleQ := B ++ A ++ Certificate.product B A
  have zero_of_later : ∀ (cert : Certificate.Cert (CollectionLetter C D)),
      Certificate.AllWords (LaterThan (.x q.i)) cert →
      Certificate.AllWords (fun word => word.count (.x q.i) ≤ 0) cert := by
    intro cert hlater term hterm
    rw [Nat.le_zero, List.count_eq_zero]
    intro hl
    exact (lt_irrefl (BasicLetter.x q.i : CollectionLetter C D))
      (hlater term hterm (BasicLetter.x q.i) hl)
  have hA0 := zero_of_later A (higherPowerCert_later C D hclass (.x q.i))
  have hQ0 := zero_of_later Q
    (allWords_weakCommPowerCert_later C D hclass q.i q.j q.2.1)
  have hR0 := zero_of_later R
    (allWords_weakCommPowerCert_later C D hclass q.i q.k
      (q.2.1.trans q.2.2))
  have hT0 := zero_of_later T (allWords_weakTriplePowerCert_later C D q)
  have hB1 : Certificate.AllWords (fun word => word.count (.x q.i) ≤ 1) B := by
    intro term hterm
    simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst term
    simpa using List.count_le_length
      (a := (BasicLetter.x q.i : CollectionLetter C D))
      (l := [(BasicLetter.x q.j : CollectionLetter C D)])
  have hK1 : Certificate.AllWords (fun word => word.count (.x q.i) ≤ 1) K := by
    intro term hterm
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst term
    simpa using List.count_le_length
      (a := (BasicLetter.x q.i : CollectionLetter C D))
      (l := [(BasicLetter.x q.k : CollectionLetter C D)])
  have hmiddleR : Certificate.AllWords
      (fun word => word.count (.x q.i) ≤ 1) middleR := by
    dsimp only [middleR]
    rw [Certificate.allWords_append, Certificate.allWords_append]
    exact ⟨⟨hK1, fun term hterm => (hA0 term hterm).trans (by omega)⟩,
      by simpa using allWords_product_count_le C D (.x q.i) hK1 hA0⟩
  have hmiddleQ : Certificate.AllWords
      (fun word => word.count (.x q.i) ≤ 1) middleQ := by
    dsimp only [middleQ]
    rw [Certificate.allWords_append, Certificate.allWords_append]
    exact ⟨⟨hB1, fun term hterm => (hA0 term hterm).trans (by omega)⟩,
      by simpa using allWords_product_count_le C D (.x q.i) hB1 hA0⟩
  have hnil : Certificate.AllWords (fun word => word.count (.x q.i) ≤ 0)
      (nonemptyUnitProductCert ([] : List
        (Certificate.Cert (CollectionLetter C D)))) := by
    simp [nonemptyUnitProductCert, Certificate.AllWords]
  have huQ := allWords_nonemptyUnitProductCert_cons_count_le C D (.x q.i)
    Q [] 0 0 hQ0 hnil
  have huK := allWords_nonemptyUnitProductCert_cons_count_le C D (.x q.i)
    K [Q] 1 0 hK1 (by simpa using huQ)
  have huA := allWords_nonemptyUnitProductCert_cons_count_le C D (.x q.i)
    A [K, Q] 0 1 hA0 (by simpa using huK)
  have huB := allWords_nonemptyUnitProductCert_cons_count_le C D (.x q.i)
    B [A, K, Q] 1 1 hB1 (by simpa using huA)
  have hfirst := allWords_product_count_le C D (.x q.i) hB1
    (allWords_product_count_le C D (.x q.i) hmiddleR hR0)
  have hsecond := allWords_product_count_le C D (.x q.i) hmiddleQ
    (allWords_product_count_le C D (.x q.i) hK1 hQ0)
  have hthird := allWords_product_count_le C D (.x q.i) huB hT0
  change Certificate.AllWords (fun word => word.count (.x q.i) ≤ 2)
    (Certificate.product B (Certificate.product middleR R) ++
      Certificate.product middleQ (Certificate.product K Q) ++
      Certificate.product (nonemptyUnitProductCert [B, A, K, Q]) T)
  rw [Certificate.allWords_append, Certificate.allWords_append]
  exact ⟨⟨by simpa using hfirst, by simpa using hsecond⟩,
    by simpa using hthird⟩

theorem minWeight_weakFirstXXDisplayedCert (hclass : gamma G 5 = ⊥)
    (q : WeakTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 4
      (weakFirstXXDisplayedCert C D q) := by
  have hA := minWeight_higherPowerCert C D hclass (.x q.i)
  have hQ := minWeight_weakCommPowerCert C D hclass q.i q.j q.2.1
  have hR := minWeight_weakCommPowerCert C D hclass q.i q.k
    (q.2.1.trans q.2.2)
  have hT := minWeight_weakTriplePowerCert C D q
  have hActx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x q.j, .x q.k] [] hA
  have hRctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x q.j] [] hR
  have hQctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [.x q.k] [] hQ
  change Certificate.AllWords (fun word =>
    4 ≤ Certificate.weight (collectionLetterWeight C D) word)
    (Certificate.context [.x q.j, .x q.k] []
        (higherPowerCert C D (.x q.i)) ++
      Certificate.context [.x q.j] []
        (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)) ++
      Certificate.context [.x q.k] []
        (weakCommPowerCert C D q.i q.j q.2.1) ++
      weakTriplePowerCert C D q)
  repeat' rw [Certificate.allWords_append]
  exact ⟨⟨⟨by simpa [Certificate.weight, collectionLetterWeight] using hActx,
    by simpa [Certificate.weight, collectionLetterWeight] using hRctx⟩,
    by simpa [Certificate.weight, collectionLetterWeight] using hQctx⟩, hT⟩

theorem allWords_weakFirstXXDisplayedCert_atLeast
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s) :
    Certificate.AllWords (AtLeast (.x q.i))
      (weakFirstXXDisplayedCert C D q) := by
  have hA : Certificate.AllWords (AtLeast (.x q.i))
      (higherPowerCert C D (.x q.i)) := by
    intro term hterm l hl
    exact (higherPowerCert_later C D hclass (.x q.i) term hterm l hl).le
  have hQ : Certificate.AllWords (AtLeast (.x q.i))
      (weakCommPowerCert C D q.i q.j q.2.1) := by
    intro term hterm l hl
    exact (allWords_weakCommPowerCert_later C D hclass q.i q.j q.2.1
      term hterm l hl).le
  have hR : Certificate.AllWords (AtLeast (.x q.i))
      (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)) := by
    intro term hterm l hl
    exact (allWords_weakCommPowerCert_later C D hclass q.i q.k
      (q.2.1.trans q.2.2) term hterm l hl).le
  have hT : Certificate.AllWords (AtLeast (.x q.i))
      (weakTriplePowerCert C D q) := by
    intro term hterm l hl
    exact (allWords_weakTriplePowerCert_later C D q term hterm l hl).le
  have hj : ∀ l ∈ ([.x q.j] : List (CollectionLetter C D)),
      (.x q.i : CollectionLetter C D) ≤ l := by
    intro l hl
    have : l = (.x q.j : CollectionLetter C D) := by simpa using hl
    subst l
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
    simpa using q.2.1
  have hk : ∀ l ∈ ([.x q.k] : List (CollectionLetter C D)),
      (.x q.i : CollectionLetter C D) ≤ l := by
    intro l hl
    have : l = (.x q.k : CollectionLetter C D) := by simpa using hl
    subst l
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.1.trans q.2.2
  change Certificate.AllWords (AtLeast (.x q.i))
    (Certificate.context [.x q.j, .x q.k] []
        (higherPowerCert C D (.x q.i)) ++
      Certificate.context [.x q.j] []
        (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)) ++
      Certificate.context [.x q.k] []
        (weakCommPowerCert C D q.i q.j q.2.1) ++
      weakTriplePowerCert C D q)
  repeat' rw [Certificate.allWords_append]
  exact ⟨⟨⟨allWords_context_letters C D [.x q.j, .x q.k] [] _
      (by intro l hl; rcases List.mem_cons.mp hl with hl | hl
          · exact hj l (by simp [hl])
          · exact hk l (by simpa using hl)) (by simp) hA,
    allWords_context_letters C D [.x q.j] [] _ hj (by simp) hR⟩,
    allWords_context_letters C D [.x q.k] [] _ hk (by simp) hQ⟩, hT⟩

theorem allWords_weakFirstXXDisplayedCert_count
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s) :
    Certificate.AllWords (fun word => word.count (.x q.i) ≤ 2)
      (weakFirstXXDisplayedCert C D q) := by
  have hA0 : Certificate.AllWords (fun word => word.count (.x q.i) = 0)
      (higherPowerCert C D (.x q.i)) := by
    intro term hterm
    rw [List.count_eq_zero]
    intro hl
    exact (lt_irrefl (BasicLetter.x q.i : CollectionLetter C D))
      (higherPowerCert_later C D hclass (.x q.i) term hterm
        (BasicLetter.x q.i) hl)
  have hQ0 : Certificate.AllWords (fun word => word.count (.x q.i) = 0)
      (weakCommPowerCert C D q.i q.j q.2.1) := by
    intro term hterm
    rw [List.count_eq_zero]
    intro hl
    exact (lt_irrefl (BasicLetter.x q.i : CollectionLetter C D))
      (allWords_weakCommPowerCert_later C D hclass q.i q.j q.2.1
        term hterm (BasicLetter.x q.i) hl)
  have hR0 : Certificate.AllWords (fun word => word.count (.x q.i) = 0)
      (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)) := by
    intro term hterm
    rw [List.count_eq_zero]
    intro hl
    exact (lt_irrefl (BasicLetter.x q.i : CollectionLetter C D))
      (allWords_weakCommPowerCert_later C D hclass q.i q.k
        (q.2.1.trans q.2.2) term hterm (BasicLetter.x q.i) hl)
  have hT0 : Certificate.AllWords (fun word => word.count (.x q.i) = 0)
      (weakTriplePowerCert C D q) := by
    intro term hterm
    rw [List.count_eq_zero]
    intro hl
    exact (lt_irrefl (BasicLetter.x q.i : CollectionLetter C D))
      (allWords_weakTriplePowerCert_later C D q term hterm
        (BasicLetter.x q.i) hl)
  change Certificate.AllWords (fun word => word.count (.x q.i) ≤ 2)
    (Certificate.context [.x q.j, .x q.k] []
        (higherPowerCert C D (.x q.i)) ++
      Certificate.context [.x q.j] []
        (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)) ++
      Certificate.context [.x q.k] []
        (weakCommPowerCert C D q.i q.j q.2.1) ++
      weakTriplePowerCert C D q)
  repeat' rw [Certificate.allWords_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun term hterm => by
    have := hT0 term hterm; omega⟩
  · intro term hterm
    simp only [Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil, List.count_append, hA0 source hsource,
      add_zero]
    exact List.count_le_length
  · intro term hterm
    simp only [Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil, List.count_append, hR0 source hsource,
      add_zero]
    have hc := List.count_le_length
      (a := (BasicLetter.x q.i : CollectionLetter C D))
      (l := [(BasicLetter.x q.j : CollectionLetter C D)])
    have hc' : ([BasicLetter.x q.j] :
        List (CollectionLetter C D)).count (.x q.i) ≤ 1 := by
      simpa using hc
    exact hc'.trans (by omega)
  · intro term hterm
    simp only [Certificate.context, List.mem_map] at hterm
    rcases hterm with ⟨source, hsource, rfl⟩
    simp only [List.append_nil, List.count_append, hQ0 source hsource,
      add_zero]
    have hc := List.count_le_length
      (a := (BasicLetter.x q.i : CollectionLetter C D))
      (l := [(BasicLetter.x q.k : CollectionLetter C D)])
    have hc' : ([BasicLetter.x q.k] :
        List (CollectionLetter C D)).count (.x q.i) ≤ 1 := by
      simpa using hc
    exact hc'.trans (by omega)

theorem allWords_weakFirstXXDisplayedCert_ordered
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s) :
    Certificate.AllWords OrderedWord (weakFirstXXDisplayedCert C D q) := by
  have hAord : Certificate.AllWords OrderedWord
      (higherPowerCert C D (.x q.i)) := by
    rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
    exact allWords_deltaProductCert_ordered C D _
      (collectionWord_ordered C D _)
  have hQord := allWords_weakCommPowerCert_ordered C D hclass
    q.i q.j q.2.1
  have hRord := allWords_weakCommPowerCert_ordered C D hclass
    q.i q.k (q.2.1.trans q.2.2)
  have hTord := allWords_weakTriplePowerCert_ordered C D q
  have hAletters := allWords_higherPower_x_letters_weight_ge_two
    C D hclass q.i
  have weakLetters : ∀ (a b : Fin C.s) (hab : a ≤ b),
      Certificate.AllWords (fun word => ∀ l ∈ word,
        3 ≤ collectionLetterWeight C D l)
        (weakCommPowerCert C D a b hab) := by
    intro a b hab
    rw [weakCommPowerCert]
    split_ifs with h
    · exact allWords_commPowerCert_letters_weight_ge_three C D hclass
        (StrictPair.mk a b h)
    · simp [Certificate.AllWords]
  have hQletters := weakLetters q.i q.j q.2.1
  have hRletters := weakLetters q.i q.k (q.2.1.trans q.2.2)
  have hjk : (BasicLetter.x q.j : CollectionLetter C D) ≤ .x q.k := by
    change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
    simpa using q.2.2
  have hActx := allWords_context_ordered C D [.x q.j, .x q.k]
    (higherPowerCert C D (.x q.i)) (by simpa [OrderedWord] using hjk)
    hAord (by
      intro a ha term hterm b hb
      have hb2 := hAletters term hterm b hb
      have ha1 : collectionLetterWeight C D a = 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
      apply (collectionLetter_lt_of_weight_lt C D ?_).le
      rw [ha1]
      omega)
  have hRctx := allWords_context_ordered C D [.x q.j]
    (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2))
    (by simp [OrderedWord]) hRord (by
      intro a ha term hterm b hb
      have hb3 := hRletters term hterm b hb
      have ha' : a = (.x q.j : CollectionLetter C D) := by simpa using ha
      subst a
      apply (collectionLetter_lt_of_weight_lt C D ?_).le
      change 1 < collectionLetterWeight C D b
      omega)
  have hQctx := allWords_context_ordered C D [.x q.k]
    (weakCommPowerCert C D q.i q.j q.2.1)
    (by simp [OrderedWord]) hQord (by
      intro a ha term hterm b hb
      have hb3 := hQletters term hterm b hb
      have ha' : a = (.x q.k : CollectionLetter C D) := by simpa using ha
      subst a
      apply (collectionLetter_lt_of_weight_lt C D ?_).le
      change 1 < collectionLetterWeight C D b
      omega)
  change Certificate.AllWords OrderedWord
    (Certificate.context [.x q.j, .x q.k] []
        (higherPowerCert C D (.x q.i)) ++
      Certificate.context [.x q.j] []
        (weakCommPowerCert C D q.i q.k (q.2.1.trans q.2.2)) ++
      Certificate.context [.x q.k] []
        (weakCommPowerCert C D q.i q.j q.2.1) ++
      weakTriplePowerCert C D q)
  repeat' rw [Certificate.allWords_append]
  exact ⟨⟨⟨hActx, hRctx⟩, hQctx⟩, hTord⟩

theorem allWords_weakFirstXXDisplayedCert_smaller_of_repeat
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s) (hrepeat : q.i = q.j) :
    Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k])))
      (weakFirstXXDisplayedCert C D q) := by
  have hsuffix : AtLeast (.x q.i)
      ([.x q.j, .x q.k] : List (CollectionLetter C D)) := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
      simpa using q.2.1
    · change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
      simpa using q.2.1.trans q.2.2
  have hcount : Certificate.AllWords (fun word =>
      word.count (.x q.i) < C.d q.i +
        ([.x q.j, .x q.k] : List (CollectionLetter C D)).count (.x q.i))
      (weakFirstXXDisplayedCert C D q) := by
    intro term hterm
    have hc := allWords_weakFirstXXDisplayedCert_count C D hclass q term hterm
    have hd := C.d_ge_two q.i
    have hs : 1 ≤ ([.x q.j, .x q.k] :
        List (CollectionLetter C D)).count (.x q.i) := by
      simp [hrepeat]
    omega
  have h := allWords_context_smaller_fullPower C D (.x q.i) []
    [.x q.j, .x q.k] (weakFirstXXDisplayedCert C D q)
    (by intro l hl; nomatch hl) hsuffix
    (allWords_weakFirstXXDisplayedCert_atLeast C D hclass q) hcount
  simpa [collectionLetterModulus, Certificate.context] using h

theorem allWords_weakFirstXXLower_ordered (q : WeakTriple C.s) :
    Certificate.AllWords OrderedWord
      (Certificate.context ([] : List (CollectionLetter C D))
        [.x q.j, .x q.k]
        (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [lowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨n, _hn, rfl⟩
  change (List.replicate (n + 1) (BasicLetter.x q.i) ++
    [(BasicLetter.x q.j : CollectionLetter C D), .x q.k]).Pairwise
      (fun a b => a ≤ b)
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
  · have hjk : (BasicLetter.x q.j : CollectionLetter C D) ≤ .x q.k := by
      change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
      simpa using q.2.2
    simpa [OrderedWord] using hjk
  · intro a ha b hb
    have hai : a = (BasicLetter.x q.i : CollectionLetter C D) := by
      simpa using ha
    subst a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
      simpa using q.2.1
    · change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
      simpa using q.2.1.trans q.2.2

theorem minWeight_weakFirstXXLower (q : WeakTriple C.s) :
    Certificate.MinWeight (collectionLetterWeight C D) 3
      (Certificate.context ([] : List (CollectionLetter C D))
        [.x q.j, .x q.k]
        (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))) := by
  have hbase := minWeight_lowerBinomialCert
    (collectionLetterWeight C D) (.x q.i) (C.d q.i)
  have hctx := Certificate.minWeight_context
    (collectionLetterWeight C D) [] [.x q.j, .x q.k] hbase
  simpa [Certificate.weight, collectionLetterWeight] using hctx

theorem allWords_weakFirstXXLower_smaller_of_repeat
    (q : WeakTriple C.s) (hrepeat : q.i = q.j) :
    Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D
          (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k])))
      (Certificate.context ([] : List (CollectionLetter C D))
        [.x q.j, .x q.k]
        (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [lowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨n, hn, rfl⟩
  apply collectionExponentLT_of_first_changed C D (.x q.i)
  · intro l hli
    have hne : (.x q.i : CollectionLetter C D) ≠ l := ne_of_gt hli
    have hlj : l ≠ .x q.j := by
      intro heq
      subst l
      have hij : (BasicLetter.x q.i : CollectionLetter C D) ≤ .x q.j := by
        change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
          (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
        simpa using q.2.1
      exact (not_lt_of_ge hij) hli
    have hlk : l ≠ .x q.k := by
      intro heq
      subst l
      have hik : (BasicLetter.x q.i : CollectionLetter C D) ≤ .x q.k := by
        change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
          (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
        simpa using q.2.1.trans q.2.2
      exact (not_lt_of_ge hik) hli
    simp [wordExponent, List.count_append, List.count_replicate,
      hne, ]
  · have hnlt : n + 1 < C.d q.i := by
      have hn' : n < C.d q.i - 1 := by simpa using hn
      have hd := C.d_ge_two q.i
      omega
    have hleft :
        (List.replicate (n + 1)
          (BasicLetter.x q.i : CollectionLetter C D) ++
          [(BasicLetter.x q.j : CollectionLetter C D), .x q.k]).count
            (BasicLetter.x q.i) =
        n + 1 + ([(BasicLetter.x q.j : CollectionLetter C D), .x q.k] :
          List (CollectionLetter C D)).count (BasicLetter.x q.i) := by simp
    have hright :
        (List.replicate (C.d q.i)
          (BasicLetter.x q.i : CollectionLetter C D) ++
          [(BasicLetter.x q.j : CollectionLetter C D), .x q.k]).count
            (BasicLetter.x q.i) =
        C.d q.i + ([(BasicLetter.x q.j : CollectionLetter C D), .x q.k] :
          List (CollectionLetter C D)).count (BasicLetter.x q.i) := by simp
    simp only [wordExponent, List.nil_append]
    rw [hleft, hright]
    exact Nat.add_lt_add_right hnlt _

theorem expectedCertificate_weakFirstXXLower (q : WeakTriple C.s) :
    expectedCertificate C D
        (Certificate.context ([] : List (CollectionLetter C D))
          [.x q.j, .x q.k]
          (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))) =
      (C.d q.i : ℤ) • relationClass C D
          (CoordinateModule.cubicUnit C D q) +
        (if 1 < C.d q.i - 1 then
          binomZ (C.d q.i) 2 • relationClass C D
            (CoordinateModule.quarticUnit C D
              (WeakQuadruple.iijk q.i q.j q.k q.2.1 q.2.2))
        else 0) := by
  simp only [lowerBinomialCert, Certificate.context, List.map_map,
    expectedCertificate]
  let f : ℕ → PresentationQuotient C D :=
    ((fun term : ℤ × List (CollectionLetter C D) =>
        term.1 • expectedWord C D term.2) ∘
      (fun term : ℤ × List (CollectionLetter C D) =>
        (term.1, [] ++ term.2 ++ [.x q.j, .x q.k])) ∘
      fun n => ((Nat.choose (C.d q.i) (n + 1) : ℤ),
        List.replicate (n + 1) (.x q.i)))
  change (((Finset.range (C.d q.i - 1)).toList.map f).sum) = _
  rw [Finset.sum_map_toList,
    sum_range_eq_first_two_of_tail_zero f (C.d q.i - 1)]
  · have hf0 : f 0 = (C.d q.i : ℤ) • relationClass C D
        (CoordinateModule.cubicUnit C D q) := by
      dsimp [f]
      simp only [Nat.choose_one_right, 
        ]
      rw [expectedWord_cubic C D q.i q.j q.k q.2.1 q.2.2]
      rfl
    have hf1 : f 1 = binomZ (C.d q.i) 2 • relationClass C D
        (CoordinateModule.quarticUnit C D
          (WeakQuadruple.iijk q.i q.j q.k q.2.1 q.2.2)) := by
      dsimp [f]
      rw [expectedWord_quartic C D q.i q.i q.j q.k le_rfl
        q.2.1 q.2.2]
      rfl
    rw [hf0, hf1]
    have hd := C.d_ge_two q.i
    simp [show 0 < C.d q.i - 1 by omega]
  · intro n hn
    dsimp [f]
    rw [expectedWord_eq_zero_of_weight_ge_five C D, smul_zero]
    simp [Certificate.weight, collectionLetterWeight]
    omega

theorem expectedCertificate_weakFirstXXDisplayed_eq_relationLeft
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s) :
    expectedCertificate C D (weakFirstXXDisplayedCert C D q) =
      (C.d q.i : ℤ) • relationClass C D
          (CoordinateModule.cubicUnit C D q) +
        binomZ (C.d q.i) 2 • relationClass C D
          (CoordinateModule.quarticUnit C D
            (WeakQuadruple.iijk q.i q.j q.k q.2.1 q.2.2)) := by
  have hrel : relationClass C D (relationV C D q) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relationSubmodule C D)).2
      (relationV_mem_relationSubmodule C D q)
  simp only [relationV, relationClass, map_sub, map_add, map_zsmul] at hrel
  rw [expectedCertificate_weakFirstXXDisplayedCert C D hclass q]
  simp only [relationClass, map_add]
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    _ = (C.d q.i : ℤ) • (relationSubmodule C D).mkQ
            (CoordinateModule.cubicUnit C D q) +
          binomZ (C.d q.i) 2 • (relationSubmodule C D).mkQ
            (CoordinateModule.quarticUnit C D
              (WeakQuadruple.iijk q.i q.j q.k q.2.1 q.2.2)) -
        (relationSubmodule C D).mkQ
          (Bxxy C D q.i (WeakPair.mk q.j q.k q.2.2)) -
        (relationSubmodule C D).mkQ (alphaXZ C D q.i q.k q.j) -
        (relationSubmodule C D).mkQ (alphaXZ C D q.i q.j q.k) -
        (relationSubmodule C D).mkQ
          (CoordinateModule.centralElement C D
            (triplePowerCommutator C q)) := by abel
    _ = 0 := hrel

theorem expectedCertificate_weakFirstXXFullCert
    (hclass : gamma G 5 = ⊥) (q : WeakTriple C.s)
    (error : Certificate.Cert (CollectionLetter C D))
    (herror : expectedCertificate C D error = 0) :
    expectedCertificate C D
        (weakFirstXXDisplayedCert C D q ++ error ++ Certificate.scale (-1)
          (Certificate.context [] [.x q.j, .x q.k]
            (lowerBinomialCert (.x q.i) (C.d q.i)))) =
      expectedWord C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k]) := by
  rw [expectedCertificate_append, expectedCertificate_append,
    expectedCertificate_weakFirstXXDisplayed_eq_relationLeft C D hclass q,
    herror, expectedCertificate_scale, expectedCertificate_weakFirstXXLower C D q]
  simp only [add_zero, neg_smul]
  have hd := C.d_ge_two q.i
  rcases eq_or_lt_of_le hd with hd2 | hd2
  · have hd' : C.d q.i = 2 := by omega
    have hword : expectedWord C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k]) =
      relationClass C D (CoordinateModule.quarticUnit C D
        (WeakQuadruple.iijk q.i q.j q.k q.2.1 q.2.2)) := by
      simpa [hd', WeakQuadruple.iijk] using expectedWord_quartic C D
        q.i q.i q.j q.k le_rfl q.2.1 q.2.2
    rw [hword, hd']
    norm_num [binomZ]
  · have hd3 : 3 ≤ C.d q.i := by omega
    have hword : expectedWord C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k]) = 0 := by
      apply expectedWord_eq_zero_of_weight_ge_five C D
      simp [Certificate.weight, collectionLetterWeight]
      omega
    rw [hword]
    simp only [show 1 < C.d q.i - 1 by omega, if_true, ]
    abel

/-- H8--H9 for the repeated first index (`i = j`), including the fully
diagonal case.  Weak commutator certificates make the vanishing diagonal
corrections literal, so the legal relation V is used without inventing an
out-of-range relation. -/
theorem psi_xFull_before_xx_repeat (hclass : gamma G 5 = ⊥)
    (q : WeakTriple C.s) (hrepeat : q.i = q.j)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k])))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k])) :
    psi C D hclass
        (orderedWordI3 C D
          (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k])
          hweight) =
      expectedWord C D
        (List.replicate (C.d q.i) (.x q.i) ++ [.x q.j, .x q.k]) := by
  classical
  let suffix : List (CollectionLetter C D) := [.x q.j, .x q.k]
  let original : List (CollectionLetter C D) :=
    List.replicate (C.d q.i) (.x q.i) ++ suffix
  let source := weakFirstXXErrorSource C D q
  have hsuffix : AtLeast (.x q.i) suffix := by
    intro l hl
    simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.j)).val
      simpa using q.2.1
    · change (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.i)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.x q.k)).val
      simpa using q.2.1.trans q.2.2
  have hsourceAt : Certificate.AllWords (AtLeast (.x q.i)) source :=
    allWords_weakFirstXXErrorSource_atLeast C D hclass q
  have horiginalCount : original.count (.x q.i) =
      C.d q.i + suffix.count (.x q.i) := by
    simp [original, List.count_append]
  have hsuffixOne : 1 ≤ suffix.count (.x q.i) := by
    simp [suffix, hrepeat]
  have hsourceCount : Certificate.AllWords (fun word =>
      word.count (.x q.i) < original.count (.x q.i)) source := by
    intro term hterm
    have hc := allWords_weakFirstXXErrorSource_count C D hclass q term hterm
    rw [horiginalCount]
    have hd := C.d_ge_two q.i
    omega
  have horiginalEarlier : ∀ l < (.x q.i : CollectionLetter C D),
      original.count l = ([] : List (CollectionLetter C D)).count l := by
    intro l hli
    have hrepZero : (List.replicate (C.d q.i)
        (BasicLetter.x q.i : CollectionLetter C D)).count l = 0 := by
      apply List.count_eq_zero.mpr
      intro hl
      have heq := List.eq_of_mem_replicate hl
      exact (ne_of_gt hli) heq.symm
    have hsuffixZero : suffix.count l = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (not_lt_of_ge (hsuffix l hl)) hli
    simp [original, List.count_append, hrepZero, hsuffixZero]
  obtain ⟨error, herrorEval, herrorOrdered, herrorWeight,
      herrorSmaller⟩ :=
    exists_contextualCollectedCertificate_smaller C D hclass (.x q.i)
      [] original source 5 (by simp [OrderedWord])
      (by intro l hl; nomatch hl) hsourceAt hsourceCount
      horiginalEarlier (minWeight_weakFirstXXErrorSource C D hclass q)
  have herrorEval' : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l)) error =
      Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) source := by
    simpa using herrorEval
  have herrorWeight' : Certificate.MinWeight
      (collectionLetterWeight C D) 5 error := by
    simpa [Certificate.weight] using herrorWeight
  have herrorExpected : expectedCertificate C D error = 0 := by
    apply expectedCertificate_eq_zero_of_allWords C D
    intro term hterm
    apply expectedWord_eq_zero_of_weight_ge_five C D
    exact herrorWeight' term hterm
  let lower := Certificate.context
    ([] : List (CollectionLetter C D)) suffix
      (lowerBinomialCert (.x q.i : CollectionLetter C D) (C.d q.i))
  let cert := weakFirstXXDisplayedCert C D q ++ error ++
    Certificate.scale (-1) lower
  have hordered : Certificate.AllWords OrderedWord cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨allWords_weakFirstXXDisplayedCert_ordered C D hclass q,
      herrorOrdered⟩,
      by simpa [lower, suffix] using allWords_weakFirstXXLower_ordered C D q⟩
  have hcertWeight : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    dsimp only [cert]
    change Certificate.AllWords (fun word =>
      3 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (weakFirstXXDisplayedCert C D q ++ error ++ Certificate.scale (-1) lower)
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro term hterm
      exact (minWeight_weakFirstXXDisplayedCert C D hclass q term hterm).trans'
        (by omega)
    · intro term hterm
      exact (herrorWeight' term hterm).trans' (by omega)
    · simpa [lower, suffix] using minWeight_weakFirstXXLower C D q
  have hdisplaySmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) (weakFirstXXDisplayedCert C D q) := by
    simpa [original, suffix] using
      allWords_weakFirstXXDisplayedCert_smaller_of_repeat C D hclass q hrepeat
  have hlowerSmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) lower := by
    simpa [original, suffix, lower] using
      allWords_weakFirstXXLower_smaller_of_repeat C D q hrepeat
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨hdisplaySmaller, herrorSmaller⟩, hlowerSmaller⟩
  have hdisplayError : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l))
        (weakFirstXXDisplayedCert C D q ++ error) =
      delta G (C.x q.i ^ C.d q.i) * delta G (C.x q.j) *
        delta G (C.x q.k) := by
    rw [Certificate.eval_append, herrorEval', ← Certificate.eval_append]
    exact eval_weakFirstXXDisplayed_add_error C D hclass q
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D original (by simpa [original, suffix] using hweight) := by
    apply Subtype.ext
    rw [coe_certificateI3, coe_orderedWordI3]
    dsimp only [cert]
    rw [Certificate.eval_append, hdisplayError, Certificate.eval_scale]
    dsimp only [lower]
    rw [Certificate.eval_context, eval_lowerBinomialCert]
    simp only [Certificate.evalWord_nil, one_mul]
    have hsuffixEval : Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) suffix =
        delta G (C.x q.j) * delta G (C.x q.k) := by
      simp [suffix, Certificate.evalWord, collectionLetterValue]
    rw [hsuffixEval]
    have horiginalEval : Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) original =
        delta G (C.x q.i) ^ C.d q.i *
          (delta G (C.x q.j) * delta G (C.x q.k)) := by
      simp [original, suffix, Certificate.evalWord, collectionLetterValue]
    rw [horiginalEval]
    have hfull := delta_pow_eq_power_delta_sub_lower (C.x q.i)
      (by have hd := C.d_ge_two q.i; omega : 1 ≤ C.d q.i)
    rw [hfull]
    noncomm_ring
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D original) ih cert hordered hcertWeight hsmaller
  rw [harg] at hpsi
  rw [hpsi]
  simpa [cert, lower, original, suffix] using
    expectedCertificate_weakFirstXXFullCert C D hclass q error herrorExpected

def singletonReplacement {Letter : Type*}
    (f : Letter → Certificate.Cert Letter) :
    List Letter → Certificate.Cert Letter
  | [l] => f l
  | _ => []

theorem Certificate.bind_eq_nil_of_replacement_nil {Letter : Type*}
    (cert : Certificate.Cert Letter)
    (replacement : List Letter → Certificate.Cert Letter)
    (h : ∀ term ∈ cert, replacement term.2 = []) :
    Certificate.bind cert replacement = [] := by
  induction cert with
  | nil => simp [Certificate.bind]
  | cons term tail ih =>
      simp only [Certificate.bind, List.flatMap_cons, h term (by simp),
        Certificate.scale, List.map_nil, List.nil_append]
      exact ih (by
        intro source hsource
        exact h source (by simp [hsource]))

theorem bind_deltaProductCert_singletonReplacement {Letter : Type*}
    [Fintype Letter] [LinearOrder Letter]
    (word : List Letter) (f : Letter → Certificate.Cert Letter) :
    Certificate.bind (deltaProductCert word) (singletonReplacement f) =
      word.flatMap f := by
  induction word with
  | nil => simp [deltaProductCert, Certificate.bind]
  | cons head tail ih =>
      have hproduct : Certificate.bind
          (Certificate.product [(1, [head])] (deltaProductCert tail))
          (singletonReplacement f) = [] := by
        apply Certificate.bind_eq_nil_of_replacement_nil
        intro term hterm
        simp only [Certificate.product, List.mem_flatMap,
          List.mem_map] at hterm
        rcases hterm with ⟨left, hleft, right, hright, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hleft
        subst left
        have hnonempty := (allWords_deltaProductCert
          (word := tail) (P := fun _ => True)
          (by intro l hl; trivial)) right hright |>.1
        cases hword : right.2 with
        | nil => exact (hnonempty hword).elim
        | cons next rest => simp [singletonReplacement]
      have hbind : ∀ (a b : Certificate.Cert Letter),
          Certificate.bind (a ++ b) (singletonReplacement f) =
            Certificate.bind a (singletonReplacement f) ++
              Certificate.bind b (singletonReplacement f) := by
        intro a b
        simp [Certificate.bind]
      rw [deltaProductCert, hbind, hbind, ih, hproduct]
      simp [Certificate.bind, singletonReplacement, Certificate.scale]

noncomputable def yyDisplayedCert (k l : Fin C.t) :
    Certificate.Cert (CollectionLetter C D) :=
  if h : k < l then
    [(1, [.y k, .y l])] ++
      normalDifferenceCert C D (yyCommutator C (StrictPair.mk k l h) : G)
  else [(1, [.y l, .y k])]

noncomputable def yyInterchangeErrorCert (k l : Fin C.t) :
    Certificate.Cert (CollectionLetter C D) :=
  if h : k < l then
    let K := normalDifferenceCert C D
      (yyCommutator C (StrictPair.mk k l h) : G)
    Certificate.context [.y l] [] K ++
      Certificate.context [.y k] [] K ++
      Certificate.context [.y k, .y l] [] K
  else []

theorem eval_yyDisplayed_add_error (k l : Fin C.t) :
    Certificate.eval (fun a => delta G (collectionLetterValue C D a))
        (yyDisplayedCert C D k l ++ yyInterchangeErrorCert C D k l) =
      delta G (C.y l) * delta G (C.y k) := by
  by_cases h : k < l
  · let value : CollectionLetter C D → ZG G :=
      fun a => delta G (collectionLetterValue C D a)
    let K := delta G (yyCommutator C (StrictPair.mk k l h) : G)
    have hK : Certificate.eval value
        (normalDifferenceCert C D
          (yyCommutator C (StrictPair.mk k l h) : G)) = K :=
      eval_normalDifferenceCert C D _
    have hdelta := delta_interchange (G := G) (C.y l) (C.y k)
    change delta G (C.y l) * delta G (C.y k) =
      delta G (C.y k) * delta G (C.y l) + K +
        delta G (C.y l) * K + delta G (C.y k) * K +
        delta G (C.y k) * delta G (C.y l) * K at hdelta
    have hdisp : Certificate.eval value (yyDisplayedCert C D k l) =
        delta G (C.y k) * delta G (C.y l) + K := by
      rw [yyDisplayedCert, dif_pos h, Certificate.eval_append, hK]
      simp [value, Certificate.eval, Certificate.evalWord,
        collectionLetterValue]
    have herr : Certificate.eval value (yyInterchangeErrorCert C D k l) =
        delta G (C.y l) * K + delta G (C.y k) * K +
          delta G (C.y k) * delta G (C.y l) * K := by
      rw [yyInterchangeErrorCert, dif_pos h]
      simp only [Certificate.eval_append, Certificate.eval_context,
        Certificate.evalWord_nil, mul_one, hK]
      simp [value, Certificate.evalWord, collectionLetterValue]
    change Certificate.eval value
        (yyDisplayedCert C D k l ++ yyInterchangeErrorCert C D k l) = _
    rw [Certificate.eval_append, hdisp, herr, hdelta]
    noncomm_ring
  · rw [yyDisplayedCert, dif_neg h, yyInterchangeErrorCert, dif_neg h]
    simp [Certificate.eval, Certificate.evalWord, collectionLetterValue]

theorem expectedCertificate_yyDisplayedCert (k l : Fin C.t) :
    expectedCertificate C D (yyDisplayedCert C D k l) =
      relationClass C D
        (CoordinateModule.yyUnit C D (sortedWeakPair k l)) +
      (if h : k < l then relationClass C D
        (CoordinateModule.centralElement C D
          (yyCommutator C (StrictPair.mk k l h))) else 0) := by
  by_cases h : k < l
  · rw [yyDisplayedCert, dif_pos h, expectedCertificate_append,
      expectedCertificate_normalDifference_gamma4 C D]
    simp only [expectedCertificate_cons, expectedCertificate_nil, one_smul,
      add_zero, expectedWord_yy C D k l h.le, sortedWeakPair_of_le k l h.le,
      dif_pos h]
  · have hlk : l ≤ k := le_of_not_gt h
    by_cases heq : l = k
    · subst l
      simp [yyDisplayedCert, expectedWord_yy, sortedWeakPair]
    · have hlk' : l < k := lt_of_le_of_ne hlk heq
      rw [yyDisplayedCert, dif_neg h]
      simp only [expectedCertificate_cons, expectedCertificate_nil, one_smul,
        add_zero, expectedWord_yy C D l k hlk,
        sortedWeakPair_of_lt k l hlk', dif_neg h]

noncomputable def xFullYDisplayedReplacement (k : Fin C.t) :
    List (CollectionLetter C D) → Certificate.Cert (CollectionLetter C D)
  | [.y l] => yyDisplayedCert C D k l
  | _ => []

noncomputable def xFullYErrorReplacement (k : Fin C.t) :
    List (CollectionLetter C D) → Certificate.Cert (CollectionLetter C D)
  | [.y l] => yyInterchangeErrorCert C D k l
  | word => [(1, word ++ [.y k])]

noncomputable def xFullYDisplayedCert (i : Fin C.s) (k : Fin C.t) :
    Certificate.Cert (CollectionLetter C D) :=
  Certificate.bind (higherPowerCert C D (.x i))
    (xFullYDisplayedReplacement C D k)

noncomputable def xFullYErrorSource (i : Fin C.s) (k : Fin C.t) :
    Certificate.Cert (CollectionLetter C D) :=
  Certificate.bind (higherPowerCert C D (.x i))
    (xFullYErrorReplacement C D k)

theorem eval_xFullY_replacement (k : Fin C.t)
    (word : List (CollectionLetter C D)) :
    Certificate.eval (fun a => delta G (collectionLetterValue C D a))
          (xFullYDisplayedReplacement C D k word) +
        Certificate.eval (fun a => delta G (collectionLetterValue C D a))
          (xFullYErrorReplacement C D k word) =
      Certificate.evalWord (fun a => delta G (collectionLetterValue C D a))
          word * delta G (C.y k) := by
  cases word with
  | nil =>
      simp [xFullYDisplayedReplacement, xFullYErrorReplacement,
        Certificate.eval, Certificate.evalWord, collectionLetterValue]
  | cons head tail =>
      cases head with
      | x i =>
          simp [xFullYDisplayedReplacement, xFullYErrorReplacement,
            Certificate.eval, Certificate.evalWord, collectionLetterValue]
          noncomm_ring
      | z l =>
          simp [xFullYDisplayedReplacement, xFullYErrorReplacement,
            Certificate.eval, Certificate.evalWord, collectionLetterValue]
          noncomm_ring
      | central m =>
          simp [xFullYDisplayedReplacement, xFullYErrorReplacement,
            Certificate.eval, Certificate.evalWord, collectionLetterValue]
          noncomm_ring
      | y l =>
          cases tail with
          | nil =>
              simpa [xFullYDisplayedReplacement, xFullYErrorReplacement]
                using eval_yyDisplayed_add_error C D k l
          | cons next rest =>
              simp [xFullYDisplayedReplacement, xFullYErrorReplacement,
                Certificate.eval, Certificate.evalWord, collectionLetterValue]
              noncomm_ring

theorem Certificate.eval_bind_pair_mul_right {Letter R : Type*} [Ring R]
    (letterValue : Letter → R) (cert : Certificate.Cert Letter)
    (first second : List Letter → Certificate.Cert Letter) (right : R)
    (hreplacement : ∀ word,
      Certificate.eval letterValue (first word) +
        Certificate.eval letterValue (second word) =
          Certificate.evalWord letterValue word * right) :
    Certificate.eval letterValue (Certificate.bind cert first) +
        Certificate.eval letterValue (Certificate.bind cert second) =
      Certificate.eval letterValue cert * right := by
  induction cert with
  | nil => simp [Certificate.bind]
  | cons term tail ih =>
      rw [show Certificate.bind (term :: tail) first =
          Certificate.scale term.1 (first term.2) ++
            Certificate.bind tail first by rfl,
        show Certificate.bind (term :: tail) second =
          Certificate.scale term.1 (second term.2) ++
            Certificate.bind tail second by rfl]
      rw [Certificate.eval_append, Certificate.eval_append,
        Certificate.eval_scale, Certificate.eval_scale,
        Certificate.eval_cons, add_mul]
      calc
        _ = term.1 •
              (Certificate.eval letterValue (first term.2) +
                Certificate.eval letterValue (second term.2)) +
            (Certificate.eval letterValue (Certificate.bind tail first) +
              Certificate.eval letterValue (Certificate.bind tail second)) := by
              rw [smul_add]
              abel
        _ = term.1 • (Certificate.evalWord letterValue term.2 * right) +
            Certificate.eval letterValue tail * right := by
              rw [hreplacement, ih]
        _ = term.1 • Certificate.evalWord letterValue term.2 * right +
            Certificate.eval letterValue tail * right := by
              rw [smul_mul_assoc]

theorem eval_xFullYDisplayed_add_error (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    Certificate.eval (fun a => delta G (collectionLetterValue C D a))
        (xFullYDisplayedCert C D i k ++ xFullYErrorSource C D i k) =
      delta G (C.x i ^ C.d i) * delta G (C.y k) := by
  rw [Certificate.eval_append]
  have h := Certificate.eval_bind_pair_mul_right
    (fun a => delta G (collectionLetterValue C D a))
    (higherPowerCert C D (.x i))
    (xFullYDisplayedReplacement C D k)
    (xFullYErrorReplacement C D k) (delta G (C.y k))
    (eval_xFullY_replacement C D k)
  simpa [xFullYDisplayedCert, xFullYErrorSource,
    eval_higherPowerCert C D hclass] using h

theorem expectedCertificate_flatMap
    (items : List α) (f : α → Certificate.Cert (CollectionLetter C D)) :
    expectedCertificate C D (items.flatMap f) =
      (items.map (fun a => expectedCertificate C D (f a))).sum := by
  induction items with
  | nil => simp [expectedCertificate]
  | cons head tail ih =>
      simp [expectedCertificate_append, ih]

theorem higherPowerCert_x_eq_deltaProduct (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) :
    higherPowerCert C D (.x i) =
      deltaProductCert (collectionWord C D (xPowerBasicExponent C D i)) := by
  have hexponent : collectionExponent C D (C.x i ^ C.d i) =
      xPowerBasicExponent C D i := by
    apply (basicGroupWordEquiv C D).injective
    change basicGroupWord C D (collectionExponent C D (C.x i ^ C.d i)) =
      basicGroupWord C D (xPowerBasicExponent C D i)
    rw [basicGroupWord_collectionExponent,
      basicGroupWord_xPowerBasicExponent C D hclass]
  rw [higherPowerCert, if_pos (by simp [collectionLetterWeight])]
  simp only [collectionLetterValue, collectionLetterModulus]
  rw [normalCollectionWord, hexponent]

theorem xFullYDisplayedReplacement_eq_singleton (k : Fin C.t) :
    xFullYDisplayedReplacement C D k = singletonReplacement
      (fun l => match l with
        | .y a => yyDisplayedCert C D k a
        | _ => []) := by
  funext word
  cases word with
  | nil => rfl
  | cons head tail =>
      cases tail with
      | nil => cases head <;> rfl
      | cons next rest => cases head <;> rfl

theorem expectedCertificate_xFullYDisplayedCert
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) (k : Fin C.t) :
    expectedCertificate C D (xFullYDisplayedCert C D i k) =
      relationClass C D (Byy C D i k + centralK C D i k) := by
  let word := collectionWord C D (xPowerBasicExponent C D i)
  let f : CollectionLetter C D → Certificate.Cert (CollectionLetter C D)
    | .y l => yyDisplayedCert C D k l
    | _ => []
  rw [xFullYDisplayedCert, higherPowerCert_x_eq_deltaProduct C D hclass i,
    xFullYDisplayedReplacement_eq_singleton C D k,
    bind_deltaProductCert_singletonReplacement word f,
    expectedCertificate_flatMap C D]
  dsimp only [word]
  rw [collectionWord]
  have hx : orderedPowerWord
      (BasicLetter.x : Fin C.s → CollectionLetter C D)
      (fun a => ((xPowerBasicExponent C D i).xExp a).val) = [] := by
    simp [xPowerBasicExponent, orderedPowerWord]
  have hz : ((orderedPowerWord
      (BasicLetter.z : Fin C.r → CollectionLetter C D)
      (fun l => ((xPowerBasicExponent C D i).zExp l).val)).map
        (fun a => expectedCertificate C D (f a))).sum = 0 := by
    apply List.sum_eq_zero
    intro value hvalue
    rcases List.mem_map.mp hvalue with ⟨letter, hletter, rfl⟩
    rcases List.mem_flatMap.mp hletter with ⟨l, _hl, hrep⟩
    have : letter = .z l := List.eq_of_mem_replicate hrep
    subst letter
    rfl
  have hc : ((orderedPowerWord
      (BasicLetter.central : Fin D.q → CollectionLetter C D)
      (fun m => ((xPowerBasicExponent C D i).centralExp m).val)).map
        (fun a => expectedCertificate C D (f a))).sum = 0 := by
    apply List.sum_eq_zero
    intro value hvalue
    rcases List.mem_map.mp hvalue with ⟨letter, hletter, rfl⟩
    rcases List.mem_flatMap.mp hletter with ⟨m, _hm, hrep⟩
    have : letter = .central m := List.eq_of_mem_replicate hrep
    subst letter
    rfl
  rw [hx]
  simp only [List.nil_append, List.map_append, List.sum_append]
  rw [sum_map_orderedPowerWord_nsmul, hz, hc, add_zero]
  simp only [add_zero]
  rw [Byy, centralK, relationClass, map_add, map_sum, map_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _hl
  simp only [xPowerBasicExponent, boundedIntFin, f]
  rw [expectedCertificate_yyDisplayedCert C D k l]
  rw [← natCast_zsmul, Int.toNat_of_nonneg (C.b_nonneg i l)]
  split_ifs with h
  · simp only [smul_add, relationClass, ← map_zsmul]
  · simp only [add_zero, relationClass,
      ← map_zsmul, map_zero]

theorem minWeight_yyInterchangeErrorCert (k l : Fin C.t) :
    Certificate.MinWeight (collectionLetterWeight C D) 6
      (yyInterchangeErrorCert C D k l) := by
  rw [yyInterchangeErrorCert]
  split_ifs with h
  · let K := normalDifferenceCert C D
      (yyCommutator C (StrictPair.mk k l h) : G)
    have hK : Certificate.MinWeight (collectionLetterWeight C D) 4 K := by
      dsimp only [K, normalDifferenceCert]
      apply minWeight_deltaProductCert
      · omega
      · exact normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
          (by omega : 4 ≤ 4) (yyCommutator C (StrictPair.mk k l h)).2
    have hl := Certificate.minWeight_context
      (collectionLetterWeight C D) [.y l] [] hK
    have hk := Certificate.minWeight_context
      (collectionLetterWeight C D) [.y k] [] hK
    have hkl := Certificate.minWeight_context
      (collectionLetterWeight C D) [.y k, .y l] [] hK
    change Certificate.AllWords (fun word =>
      6 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (Certificate.context [.y l] [] K ++
        Certificate.context [.y k] [] K ++
        Certificate.context [.y k, .y l] [] K)
    rw [Certificate.allWords_append, Certificate.allWords_append]
    exact ⟨⟨by simpa [Certificate.weight, collectionLetterWeight] using hl,
      by simpa [Certificate.weight, collectionLetterWeight] using hk⟩,
      by
        intro term hterm
        exact (hkl term hterm).trans' (by
          simp [Certificate.weight, collectionLetterWeight])⟩
  · simp [Certificate.MinWeight, Certificate.AllWords]

theorem allWords_yyInterchangeErrorCert_letters_weight_ge_two
    (k l : Fin C.t) :
    Certificate.AllWords (fun word => ∀ a ∈ word,
      2 ≤ collectionLetterWeight C D a)
      (yyInterchangeErrorCert C D k l) := by
  rw [yyInterchangeErrorCert]
  split_ifs with h
  · let K := normalDifferenceCert C D
      (yyCommutator C (StrictPair.mk k l h) : G)
    have hK : Certificate.AllWords (fun word => ∀ a ∈ word,
        2 ≤ collectionLetterWeight C D a) K := by
      dsimp only [K, normalDifferenceCert]
      have hword : ∀ a ∈ normalCollectionWord C D
          (yyCommutator C (StrictPair.mk k l h) : G),
          2 ≤ collectionLetterWeight C D a := by
        intro a ha
        have hw := normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
          (by omega : 4 ≤ 4) (yyCommutator C (StrictPair.mk k l h)).2 a ha
        omega
      have hall := allWords_deltaProductCert
        (word := normalCollectionWord C D
          (yyCommutator C (StrictPair.mk k l h) : G)) hword
      intro term hterm
      exact (hall term hterm).2
    change Certificate.AllWords (fun word => ∀ a ∈ word,
      2 ≤ collectionLetterWeight C D a)
      (Certificate.context [.y l] [] K ++
        Certificate.context [.y k] [] K ++
        Certificate.context [.y k, .y l] [] K)
    rw [Certificate.allWords_append, Certificate.allWords_append]
    exact ⟨⟨allWords_context_letters C D [.y l] [] K
        (by simp [collectionLetterWeight]) (by simp) hK,
      allWords_context_letters C D [.y k] [] K
        (by simp [collectionLetterWeight]) (by simp) hK⟩,
      allWords_context_letters C D [.y k, .y l] [] K
        (by simp [collectionLetterWeight]) (by simp) hK⟩
  · simp [Certificate.AllWords]

theorem allWords_higherPowerCert_x_nonempty_letters
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) :
    Certificate.AllWords (fun word => word ≠ [] ∧ ∀ a ∈ word,
      2 ≤ collectionLetterWeight C D a)
      (higherPowerCert C D (.x i)) := by
  have hne : Certificate.AllWords (fun word => word ≠ [])
      (higherPowerCert C D (.x i)) := by
    rw [higherPowerCert_x_eq_deltaProduct C D hclass i]
    exact fun term hterm =>
      (allWords_deltaProductCert (word := collectionWord C D
        (xPowerBasicExponent C D i)) (P := fun _ => True)
        (by intro a ha; trivial) term hterm).1
  have hletters := allWords_higherPower_x_letters_weight_ge_two
    C D hclass i
  intro term hterm
  exact ⟨hne term hterm, hletters term hterm⟩

theorem minWeight_xFullYErrorSource (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    Certificate.MinWeight (collectionLetterWeight C D) 5
      (xFullYErrorSource C D i k) := by
  rw [xFullYErrorSource]
  apply Certificate.allWords_bind
    (P := fun word => 5 ≤ Certificate.weight (collectionLetterWeight C D) word)
  intro term hterm
  have hshape := allWords_higherPowerCert_x_nonempty_letters C D hclass i
    term hterm
  cases hword : term.2 with
  | nil => exact (hshape.1 hword).elim
  | cons head tail =>
      cases head with
      | y l =>
          cases tail with
          | nil =>
              intro output houtput
              exact (minWeight_yyInterchangeErrorCert C D k l output
                (by simpa [xFullYErrorReplacement] using houtput)).trans'
                  (by omega)
          | cons next rest =>
              intro output houtput
              simp only [xFullYErrorReplacement, List.mem_cons,
                List.not_mem_nil, or_false] at houtput
              subst output
              simp only [Certificate.weight, List.map_append, List.sum_append]
              have hh := hshape.2 (.y l) (by simp [hword])
              have hn := hshape.2 next (by simp [hword])
              simp [collectionLetterWeight] at hh hn ⊢
              omega
      | z l =>
          intro output houtput
          simp only [xFullYErrorReplacement, List.mem_cons,
            List.not_mem_nil, or_false] at houtput
          subst output
          simp only [Certificate.weight, List.map_append, List.sum_append]
          simp [collectionLetterWeight]
      | central m =>
          intro output houtput
          simp only [xFullYErrorReplacement, List.mem_cons,
            List.not_mem_nil, or_false] at houtput
          subst output
          simp only [Certificate.weight, List.map_append, List.sum_append]
          simp [collectionLetterWeight]
          omega
      | x a =>
          have hh := hshape.2 (.x a) (by simp [hword])
          simp [collectionLetterWeight] at hh

theorem allWords_xFullYErrorSource_later
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) (k : Fin C.t) :
    Certificate.AllWords (LaterThan (.x i)) (xFullYErrorSource C D i k) := by
  rw [xFullYErrorSource]
  apply Certificate.allWords_bind (P := LaterThan (.x i))
    (higherPowerCert C D (.x i)) (xFullYErrorReplacement C D k)
  intro term hterm
  have hshape := allWords_higherPowerCert_x_nonempty_letters C D hclass i
    term hterm
  cases hword : term.2 with
  | nil => exact (hshape.1 hword).elim
  | cons head tail =>
      cases head with
      | y l =>
          cases tail with
          | nil =>
              intro output houtput a ha
              have hw := allWords_yyInterchangeErrorCert_letters_weight_ge_two
                C D k l output (by simpa [xFullYErrorReplacement] using houtput)
                a ha
              apply collectionLetter_lt_of_weight_lt C D
              change 1 < collectionLetterWeight C D a
              omega
          | cons next rest =>
              intro output houtput a ha
              simp only [xFullYErrorReplacement, List.mem_cons,
                List.not_mem_nil, or_false] at houtput
              subst output
              rcases List.mem_append.mp ha with ha | ha
              · have hw := hshape.2 a (by simpa [hword] using ha)
                apply collectionLetter_lt_of_weight_lt C D
                change 1 < collectionLetterWeight C D a
                omega
              · have : a = (.y k : CollectionLetter C D) := by simpa using ha
                subst a
                exact collectionLetter_lt_of_weight_lt C D (by
                  simp [collectionLetterWeight])
      | z l =>
          intro output houtput a ha
          simp only [xFullYErrorReplacement, List.mem_cons,
            List.not_mem_nil, or_false] at houtput
          subst output
          rcases List.mem_append.mp ha with ha | ha
          · have hw := hshape.2 a (by simpa [hword] using ha)
            apply collectionLetter_lt_of_weight_lt C D
            change 1 < collectionLetterWeight C D a
            omega
          · have : a = (.y k : CollectionLetter C D) := by simpa using ha
            subst a
            exact collectionLetter_lt_of_weight_lt C D (by
              simp [collectionLetterWeight])
      | central m =>
          intro output houtput a ha
          simp only [xFullYErrorReplacement, List.mem_cons,
            List.not_mem_nil, or_false] at houtput
          subst output
          rcases List.mem_append.mp ha with ha | ha
          · have hw := hshape.2 a (by simpa [hword] using ha)
            apply collectionLetter_lt_of_weight_lt C D
            change 1 < collectionLetterWeight C D a
            omega
          · have : a = (.y k : CollectionLetter C D) := by simpa using ha
            subst a
            exact collectionLetter_lt_of_weight_lt C D (by
              simp [collectionLetterWeight])
      | x a =>
          have hh := hshape.2 (.x a) (by simp [hword])
          simp [collectionLetterWeight] at hh

theorem allWords_yyDisplayedCert_ordered (k l : Fin C.t) :
    Certificate.AllWords OrderedWord (yyDisplayedCert C D k l) := by
  rw [yyDisplayedCert]
  split_ifs with h
  · rw [Certificate.allWords_append]
    constructor
    · intro term hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      have hkl : (BasicLetter.y k : CollectionLetter C D) ≤ .y l := by
        change (BasicLetter.finEquiv C.s C.t C.r D.q (.y k)).val ≤
          (BasicLetter.finEquiv C.s C.t C.r D.q (.y l)).val
        simpa using h.le
      simpa [OrderedWord] using hkl
    · rw [normalDifferenceCert]
      exact allWords_deltaProductCert_ordered C D _
        (collectionWord_ordered C D _)
  · intro term hterm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst term
    have hlk : (BasicLetter.y l : CollectionLetter C D) ≤ .y k := by
      change (BasicLetter.finEquiv C.s C.t C.r D.q (.y l)).val ≤
        (BasicLetter.finEquiv C.s C.t C.r D.q (.y k)).val
      simpa using le_of_not_gt h
    simpa [OrderedWord] using hlk

theorem minWeight_yyDisplayedCert (k l : Fin C.t) :
    Certificate.MinWeight (collectionLetterWeight C D) 4
      (yyDisplayedCert C D k l) := by
  rw [yyDisplayedCert]
  split_ifs with h
  · change Certificate.AllWords (fun word =>
      4 ≤ Certificate.weight (collectionLetterWeight C D) word)
      ([(1, [.y k, .y l])] ++
        normalDifferenceCert C D
          (yyCommutator C (StrictPair.mk k l h) : G))
    rw [Certificate.allWords_append]
    constructor
    · intro term hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      simp [Certificate.weight, collectionLetterWeight]
    · rw [normalDifferenceCert]
      apply minWeight_deltaProductCert
      · omega
      · exact normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
          (by omega : 4 ≤ 4) (yyCommutator C (StrictPair.mk k l h)).2
  · intro term hterm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst term
    simp [Certificate.weight, collectionLetterWeight]

theorem allWords_yyDisplayedCert_letters_weight_ge_two (k l : Fin C.t) :
    Certificate.AllWords (fun word => ∀ a ∈ word,
      2 ≤ collectionLetterWeight C D a) (yyDisplayedCert C D k l) := by
  rw [yyDisplayedCert]
  split_ifs with h
  · rw [Certificate.allWords_append]
    constructor
    · intro term hterm a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [collectionLetterWeight]
    · rw [normalDifferenceCert]
      have hword : ∀ a ∈ normalCollectionWord C D
          (yyCommutator C (StrictPair.mk k l h) : G),
          2 ≤ collectionLetterWeight C D a := by
        intro a ha
        have hw := normalCollectionWord_weight_ge C D (by omega : 2 ≤ 4)
          (by omega : 4 ≤ 4) (yyCommutator C (StrictPair.mk k l h)).2 a ha
        omega
      have hall := allWords_deltaProductCert
        (word := normalCollectionWord C D
          (yyCommutator C (StrictPair.mk k l h) : G)) hword
      intro term hterm
      exact (hall term hterm).2
  · intro term hterm a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst term
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [collectionLetterWeight]

theorem allWords_xFullYDisplayedCert_ordered
    (i : Fin C.s) (k : Fin C.t) :
    Certificate.AllWords OrderedWord (xFullYDisplayedCert C D i k) := by
  rw [xFullYDisplayedCert]
  apply Certificate.allWords_bind (P := OrderedWord)
  intro term hterm
  cases hword : term.2 with
  | nil => simp [xFullYDisplayedReplacement, Certificate.AllWords]
  | cons head tail =>
      cases tail with
      | nil =>
          cases head with
          | y l => exact allWords_yyDisplayedCert_ordered C D k l
          | x a => simp [xFullYDisplayedReplacement, Certificate.AllWords]
          | z a => simp [xFullYDisplayedReplacement, Certificate.AllWords]
          | central a => simp [xFullYDisplayedReplacement, Certificate.AllWords]
      | cons next rest =>
          simp [xFullYDisplayedReplacement, Certificate.AllWords]

theorem minWeight_xFullYDisplayedCert (i : Fin C.s) (k : Fin C.t) :
    Certificate.MinWeight (collectionLetterWeight C D) 4
      (xFullYDisplayedCert C D i k) := by
  rw [xFullYDisplayedCert]
  apply Certificate.allWords_bind
    (P := fun word => 4 ≤ Certificate.weight (collectionLetterWeight C D) word)
  intro term hterm
  cases hword : term.2 with
  | nil => simp [xFullYDisplayedReplacement, Certificate.AllWords]
  | cons head tail =>
      cases tail with
      | nil =>
          cases head with
          | y l => exact minWeight_yyDisplayedCert C D k l
          | x a => simp [xFullYDisplayedReplacement, Certificate.AllWords]
          | z a => simp [xFullYDisplayedReplacement, Certificate.AllWords]
          | central a => simp [xFullYDisplayedReplacement, Certificate.AllWords]
      | cons next rest =>
          simp [xFullYDisplayedReplacement, Certificate.AllWords]

theorem allWords_xFullYDisplayedCert_later
    (i : Fin C.s) (k : Fin C.t) :
    Certificate.AllWords (LaterThan (.x i)) (xFullYDisplayedCert C D i k) := by
  rw [xFullYDisplayedCert]
  apply Certificate.allWords_bind (P := LaterThan (.x i))
    (higherPowerCert C D (.x i)) (xFullYDisplayedReplacement C D k)
  intro term hterm
  cases hword : term.2 with
  | nil => simp [xFullYDisplayedReplacement, Certificate.AllWords]
  | cons head tail =>
      cases tail with
      | nil =>
          cases head with
          | y l =>
              intro output houtput a ha
              have hw := allWords_yyDisplayedCert_letters_weight_ge_two
                C D k l output houtput a ha
              apply collectionLetter_lt_of_weight_lt C D
              change 1 < collectionLetterWeight C D a
              omega
          | x a => simp [xFullYDisplayedReplacement, Certificate.AllWords]
          | z a => simp [xFullYDisplayedReplacement, Certificate.AllWords]
          | central a => simp [xFullYDisplayedReplacement, Certificate.AllWords]
      | cons next rest =>
          simp [xFullYDisplayedReplacement, Certificate.AllWords]

theorem allWords_xFullYLower_ordered (i : Fin C.s) (k : Fin C.t) :
    Certificate.AllWords OrderedWord
      (Certificate.context ([] : List (CollectionLetter C D)) [.y k]
        (lowerBinomialCert (.x i : CollectionLetter C D) (C.d i))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [lowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨n, _hn, rfl⟩
  change (List.replicate (n + 1) (BasicLetter.x i) ++
    [(BasicLetter.y k : CollectionLetter C D)]).Pairwise (fun a b => a ≤ b)
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), by simp [], ?_⟩
  intro a ha b hb
  have hai : a = (.x i : CollectionLetter C D) := by simpa using ha
  have hbk : b = (.y k : CollectionLetter C D) := by simpa using hb
  subst a
  subst b
  apply (collectionLetter_lt_of_weight_lt C D (by
    simp [collectionLetterWeight])).le

theorem minWeight_xFullYLower (i : Fin C.s) (k : Fin C.t) :
    Certificate.MinWeight (collectionLetterWeight C D) 3
      (Certificate.context ([] : List (CollectionLetter C D)) [.y k]
        (lowerBinomialCert (.x i : CollectionLetter C D) (C.d i))) := by
  have hb := minWeight_lowerBinomialCert
    (collectionLetterWeight C D) (.x i) (C.d i)
  have hc := Certificate.minWeight_context
    (collectionLetterWeight C D) [] [.y k] hb
  simpa [Certificate.weight, collectionLetterWeight] using hc

theorem allWords_xFullYLower_smaller (i : Fin C.s) (k : Fin C.t) :
    Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D (List.replicate (C.d i) (.x i) ++ [.y k])))
      (Certificate.context ([] : List (CollectionLetter C D)) [.y k]
        (lowerBinomialCert (.x i : CollectionLetter C D) (C.d i))) := by
  intro term hterm
  simp only [Certificate.context, List.mem_map] at hterm
  rcases hterm with ⟨source, hsource, rfl⟩
  simp only [lowerBinomialCert, List.mem_map] at hsource
  rcases hsource with ⟨n, hn, rfl⟩
  apply collectionExponentLT_of_first_changed C D (.x i)
  · intro l hli
    have hne : (.x i : CollectionLetter C D) ≠ l := ne_of_gt hli
    have hny : l ≠ (.y k : CollectionLetter C D) := by
      intro heq
      subst l
      exact (not_lt_of_ge (collectionLetter_lt_of_weight_lt C D (by
        simp [collectionLetterWeight])).le) hli
    simp [wordExponent, List.count_append, List.count_replicate,
      hne, ]
  · have hnlt : n + 1 < C.d i := by
      have hn' : n < C.d i - 1 := by simpa using hn
      have hd := C.d_ge_two i
      omega
    simp [wordExponent, List.count_append]
    exact hnlt

theorem expectedCertificate_xFullYLower (i : Fin C.s) (k : Fin C.t) :
    expectedCertificate C D
        (Certificate.context ([] : List (CollectionLetter C D)) [.y k]
          (lowerBinomialCert (.x i : CollectionLetter C D) (C.d i))) =
      (C.d i : ℤ) • relationClass C D
          (CoordinateModule.mixedUnit C D i k) +
        (if 1 < C.d i - 1 then
          binomZ (C.d i) 2 • relationClass C D
            (CoordinateModule.xxyUnit C D (WeakPair.ii i) k)
        else 0) := by
  simp only [lowerBinomialCert, Certificate.context, List.map_map,
    expectedCertificate]
  let f : ℕ → PresentationQuotient C D :=
    ((fun term : ℤ × List (CollectionLetter C D) =>
        term.1 • expectedWord C D term.2) ∘
      (fun term : ℤ × List (CollectionLetter C D) =>
        (term.1, [] ++ term.2 ++ [.y k])) ∘
      fun n => ((Nat.choose (C.d i) (n + 1) : ℤ),
        List.replicate (n + 1) (.x i)))
  change (((Finset.range (C.d i - 1)).toList.map f).sum) = _
  rw [Finset.sum_map_toList,
    sum_range_eq_first_two_of_tail_zero f (C.d i - 1)]
  · have hf0 : f 0 = (C.d i : ℤ) • relationClass C D
        (CoordinateModule.mixedUnit C D i k) := by
      simp [f, expectedWord_mixed]
    have hf1 : f 1 = binomZ (C.d i) 2 • relationClass C D
        (CoordinateModule.xxyUnit C D (WeakPair.ii i) k) := by
      simp [f, expectedWord_xxy, WeakPair.ii, binomZ]
    rw [hf0, hf1]
    have hd := C.d_ge_two i
    simp [show 0 < C.d i - 1 by omega]
  · intro n hn
    dsimp [f]
    rw [expectedWord_eq_zero_of_weight_ge_five C D, smul_zero]
    simp [Certificate.weight, collectionLetterWeight]
    omega

/-- Relation III identifies the collected `Y`-part of a full `X_i` power
with the mixed and `XXY` terms which survive in weights three and four. -/
theorem expectedCertificate_xFullYDisplayed_eq_relationLeft
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) (k : Fin C.t) :
    expectedCertificate C D (xFullYDisplayedCert C D i k) =
      (C.d i : ℤ) • relationClass C D
          (CoordinateModule.mixedUnit C D i k) +
        binomZ (C.d i) 2 • relationClass C D
          (CoordinateModule.xxyUnit C D (WeakPair.ii i) k) := by
  have hrel : relationClass C D (relationIII C D i k) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relationSubmodule C D)).2
      (relationIII_mem_relationSubmodule C D i k)
  simp only [relationIII, relationClass, map_sub, map_add, map_zsmul] at hrel
  rw [expectedCertificate_xFullYDisplayedCert C D hclass i k]
  simp only [relationClass, map_add]
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    _ = (C.d i : ℤ) • (relationSubmodule C D).mkQ
            (CoordinateModule.mixedUnit C D i k) +
          binomZ (C.d i) 2 • (relationSubmodule C D).mkQ
            (CoordinateModule.xxyUnit C D (WeakPair.ii i) k) -
          (relationSubmodule C D).mkQ (Byy C D i k) -
          (relationSubmodule C D).mkQ (centralK C D i k) := by abel
    _ = 0 := hrel

/-- Coordinate value of the complete H10 reduction certificate. -/
theorem expectedCertificate_xFullYFullCert
    (hclass : gamma G 5 = ⊥) (i : Fin C.s) (k : Fin C.t)
    (error : Certificate.Cert (CollectionLetter C D))
    (herror : expectedCertificate C D error = 0) :
    expectedCertificate C D
        (xFullYDisplayedCert C D i k ++ error ++ Certificate.scale (-1)
          (Certificate.context ([] : List (CollectionLetter C D)) [.y k]
            (lowerBinomialCert (.x i) (C.d i)))) =
      expectedWord C D
        (List.replicate (C.d i) (.x i) ++ [.y k]) := by
  rw [expectedCertificate_append, expectedCertificate_append,
    expectedCertificate_xFullYDisplayed_eq_relationLeft C D hclass i k,
    herror, expectedCertificate_scale, expectedCertificate_xFullYLower C D i k]
  simp only [add_zero, neg_smul]
  have hd := C.d_ge_two i
  rcases eq_or_lt_of_le hd with hd2 | hd2
  · have hd' : C.d i = 2 := by omega
    have hword : expectedWord C D
        (List.replicate (C.d i) (.x i) ++ [.y k]) =
      relationClass C D
        (CoordinateModule.xxyUnit C D (WeakPair.ii i) k) := by
      simpa [hd', WeakPair.ii] using expectedWord_xxy C D i i k le_rfl
    rw [hword, hd']
    norm_num [binomZ]
  · have hd3 : 3 ≤ C.d i := by omega
    have hword : expectedWord C D
        (List.replicate (C.d i) (.x i) ++ [.y k]) = 0 := by
      apply expectedWord_eq_zero_of_weight_ge_five C D
      simp [Certificate.weight, collectionLetterWeight]
      omega
    rw [hword]
    simp only [show 1 < C.d i - 1 by omega, if_true]
    abel

/-- H10.  A full `X_i` power immediately followed by `Y_k` is reduced by
the exact `YY` collection formula, with relation III providing the
coordinate cancellation. -/
theorem psi_xFull_before_y (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t)
    (ih : PsiInductionHypothesis C D hclass
      (wordExponent C D
        (List.replicate (C.d i) (.x i) ++ [.y k])))
    (hweight : 3 ≤ Certificate.weight (collectionLetterWeight C D)
      (List.replicate (C.d i) (.x i) ++ [.y k])) :
    psi C D hclass
        (orderedWordI3 C D
          (List.replicate (C.d i) (.x i) ++ [.y k]) hweight) =
      expectedWord C D
        (List.replicate (C.d i) (.x i) ++ [.y k]) := by
  classical
  let original : List (CollectionLetter C D) :=
    List.replicate (C.d i) (.x i) ++ [.y k]
  let source := xFullYErrorSource C D i k
  have hiy : (BasicLetter.x i : CollectionLetter C D) < .y k :=
    collectionLetter_lt_of_weight_lt C D (by
      simp [collectionLetterWeight])
  have hsourceLater : Certificate.AllWords (LaterThan (.x i)) source := by
    exact allWords_xFullYErrorSource_later C D hclass i k
  have hsourceAtLeast : Certificate.AllWords (AtLeast (.x i)) source := by
    intro term hterm l hl
    exact (hsourceLater term hterm l hl).le
  have horiginalCount : original.count (.x i) = C.d i := by
    rw [show original = List.replicate (C.d i) (.x i) ++ [.y k] by rfl,
      List.count_append, List.count_replicate_self]
    simp []
  have hsourceCount : Certificate.AllWords (fun word =>
      word.count (.x i) < original.count (.x i)) source := by
    intro term hterm
    have hzero : term.2.count (.x i) = 0 := by
      rw [List.count_eq_zero]
      intro hl
      exact (lt_irrefl (BasicLetter.x i : CollectionLetter C D))
        (hsourceLater term hterm (BasicLetter.x i) hl)
    rw [hzero, horiginalCount]
    have hd := C.d_ge_two i
    omega
  have horiginalEarlier : ∀ l < (.x i : CollectionLetter C D),
      original.count l = ([] : List (CollectionLetter C D)).count l := by
    intro l hli
    have hli' : l ≠ (.x i : CollectionLetter C D) := ne_of_lt hli
    have hlk : l ≠ (.y k : CollectionLetter C D) := by
      intro heq
      subst l
      exact (not_lt_of_ge hli.le) hiy
    simp only [List.count_nil]
    apply List.count_eq_zero.mpr
    intro hmem
    simp only [original, List.mem_append, List.mem_replicate,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact hli' h.2
    · exact hlk h
  obtain ⟨error, herrorEval, herrorOrdered, herrorWeight,
      herrorSmaller⟩ :=
    exists_contextualCollectedCertificate_smaller C D hclass (.x i)
      [] original source 5 (by simp [OrderedWord])
      (by intro l hl; nomatch hl) hsourceAtLeast hsourceCount
      horiginalEarlier (minWeight_xFullYErrorSource C D hclass i k)
  have herrorEval' : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l)) error =
      Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) source := by
    simpa using herrorEval
  have herrorWeight' : Certificate.MinWeight
      (collectionLetterWeight C D) 5 error := by
    simpa [Certificate.weight] using herrorWeight
  have herrorExpected : expectedCertificate C D error = 0 := by
    apply expectedCertificate_eq_zero_of_allWords C D
    intro term hterm
    apply expectedWord_eq_zero_of_weight_ge_five C D
    exact herrorWeight' term hterm
  let lower := Certificate.context
    ([] : List (CollectionLetter C D)) [.y k]
      (lowerBinomialCert (.x i : CollectionLetter C D) (C.d i))
  let cert := xFullYDisplayedCert C D i k ++ error ++
    Certificate.scale (-1) lower
  have hordered : Certificate.AllWords OrderedWord cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨allWords_xFullYDisplayedCert_ordered C D i k,
      herrorOrdered⟩,
      by simpa [lower] using allWords_xFullYLower_ordered C D i k⟩
  have hcertWeight : Certificate.MinWeight
      (collectionLetterWeight C D) 3 cert := by
    dsimp only [cert]
    change Certificate.AllWords (fun word =>
      3 ≤ Certificate.weight (collectionLetterWeight C D) word)
      (xFullYDisplayedCert C D i k ++ error ++ Certificate.scale (-1) lower)
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro term hterm
      exact (minWeight_xFullYDisplayedCert C D i k term hterm).trans'
        (by omega)
    · intro term hterm
      exact (herrorWeight' term hterm).trans' (by omega)
    · simpa [lower] using minWeight_xFullYLower C D i k
  have hsuffix : AtLeast (.x i)
      ([.y k] : List (CollectionLetter C D)) := by
    intro l hl
    have : l = (.y k : CollectionLetter C D) := by simpa using hl
    subst l
    exact hiy.le
  have hdisplaySmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) (xFullYDisplayedCert C D i k) := by
    have h := allWords_later_smaller_fullPowerSuffix C D (.x i)
      [.y k] hsuffix (xFullYDisplayedCert C D i k)
      (allWords_xFullYDisplayedCert_later C D i k)
    simpa [original, collectionLetterModulus] using h
  have hlowerSmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) lower := by
    simpa [original, lower] using allWords_xFullYLower_smaller C D i k
  have hsmaller : Certificate.AllWords (fun word =>
      CollectionExponentLT C D (wordExponent C D word)
        (wordExponent C D original)) cert := by
    dsimp only [cert]
    rw [Certificate.allWords_append, Certificate.allWords_append,
      Certificate.allWords_scale]
    exact ⟨⟨hdisplaySmaller, herrorSmaller⟩, hlowerSmaller⟩
  have hdisplayError : Certificate.eval
      (fun l => delta G (collectionLetterValue C D l))
        (xFullYDisplayedCert C D i k ++ error) =
      delta G (C.x i ^ C.d i) * delta G (C.y k) := by
    rw [Certificate.eval_append, herrorEval', ← Certificate.eval_append]
    exact eval_xFullYDisplayed_add_error C D hclass i k
  have harg : certificateI3 C D cert hcertWeight =
      orderedWordI3 C D original (by simpa [original] using hweight) := by
    apply Subtype.ext
    rw [coe_certificateI3, coe_orderedWordI3]
    dsimp only [cert]
    rw [Certificate.eval_append, hdisplayError, Certificate.eval_scale]
    dsimp only [lower]
    rw [Certificate.eval_context, eval_lowerBinomialCert]
    simp only [Certificate.evalWord_nil, one_mul]
    have hsuffixEval : Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) [.y k] =
        delta G (C.y k) := by
      simp [Certificate.evalWord, collectionLetterValue]
    rw [hsuffixEval]
    have horiginalEval : Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) original =
        delta G (C.x i) ^ C.d i * delta G (C.y k) := by
      dsimp only [original]
      rw [Certificate.evalWord_append]
      simp [Certificate.evalWord, collectionLetterValue]
    rw [horiginalEval]
    have hfull := delta_pow_eq_power_delta_sub_lower (C.x i)
      (by have hd := C.d_ge_two i; omega : 1 ≤ C.d i)
    rw [hfull]
    noncomm_ring
  have hpsi := psi_certificateI3_eq_expectedCertificate C D hclass
    (wordExponent C D original) ih cert hordered hcertWeight hsmaller
  rw [harg] at hpsi
  rw [hpsi]
  simpa [cert, lower, original] using
    expectedCertificate_xFullYFullCert C D hclass i k error herrorExpected

/-- An ordered word of assigned weight two is either two ordered `X`
letters or one `Y` letter.  This is the small structural split used in the
exhaustion step of H19. -/
theorem orderedWord_weight_eq_two
    (word : List (CollectionLetter C D)) (hordered : OrderedWord word)
    (hweight : Certificate.weight (collectionLetterWeight C D) word = 2) :
    (∃ i j : Fin C.s, i ≤ j ∧ word = [.x i, .x j]) ∨
      ∃ k : Fin C.t, word = [.y k] := by
  cases word with
  | nil => simp [Certificate.weight] at hweight
  | cons head tail =>
      have hsum : collectionLetterWeight C D head +
          Certificate.weight (collectionLetterWeight C D) tail = 2 := by
        simpa [Certificate.weight] using hweight
      cases head with
      | x i =>
          have htail : Certificate.weight
              (collectionLetterWeight C D) tail = 1 := by
            simp [collectionLetterWeight] at hsum
            omega
          obtain ⟨j, rfl⟩ :=
            (weight_eq_one_iff_singleton_x C D tail).mp htail
          have hletter : (BasicLetter.x i : CollectionLetter C D) ≤ .x j :=
            (List.pairwise_cons.mp hordered).1 (.x j) (by simp)
          have hij : i ≤ j := by
            change (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val ≤
              (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val at hletter
            simpa using hletter
          exact Or.inl ⟨i, j, hij, rfl⟩
      | y k =>
          have htail : Certificate.weight
              (collectionLetterWeight C D) tail = 0 := by
            simp [collectionLetterWeight] at hsum
            exact hsum
          have hnil := (weight_eq_zero_iff_nil C D tail).mp htail
          subst tail
          exact Or.inr ⟨k, rfl⟩
      | z l => simp [collectionLetterWeight] at hsum; omega
      | central m => simp [collectionLetterWeight] at hsum; omega

theorem orderedWord_singleton_context
    (selected : CollectionLetter C D)
    (before suffix : List (CollectionLetter C D))
    (hbeforeOrdered : OrderedWord before)
    (hsuffixOrdered : OrderedWord suffix)
    (hbefore : EarlierThan C D selected before)
    (hsuffix : AtLeast selected suffix) :
    OrderedWord (before ++ [selected] ++ suffix) := by
  change (before ++ [selected] ++ suffix).Pairwise (fun a b => a ≤ b)
  rw [List.pairwise_append]
  refine ⟨?_, hsuffixOrdered, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hbeforeOrdered, by simp, ?_⟩
    intro a ha b hb
    have : b = selected := by simpa using hb
    subst b
    exact (hbefore a ha).le
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha
    · exact (hbefore a ha).le.trans (hsuffix b hb)
    · have : a = selected := by simpa using ha
      subst a
      exact hsuffix b hb

/-- H19.  Every ordered augmentation product of assigned weight at least
three is evaluated by `psi` as its declared coordinate (and hence as zero
from weight five onward).  The proof is well-founded induction on the full
collection exponent vector; all recursive uses are routed through the
explicit strict-decrease certificates proved above. -/
theorem psi_orderedWord (hclass : gamma G 5 = ⊥) :
    ∀ (word : List (CollectionLetter C D)), OrderedWord word →
      ∀ hweight : 3 ≤ Certificate.weight
        (collectionLetterWeight C D) word,
      psi C D hclass (orderedWordI3 C D word hweight) =
        expectedWord C D word := by
  let P : (CollectionLetter C D → ℕ) → Prop := fun exponent =>
    ∀ (word : List (CollectionLetter C D)), OrderedWord word →
      wordExponent C D word = exponent →
      ∀ hweight : 3 ≤ Certificate.weight
        (collectionLetterWeight C D) word,
      psi C D hclass (orderedWordI3 C D word hweight) =
        expectedWord C D word
  have hall : ∀ exponent, P exponent := by
    intro exponent
    apply (collectionExponentLT_wellFounded C D).induction exponent
    intro exponent ih word hordered hexponent hweight
    by_cases hbounded : BoundedWord C D word
    · exact psi_orderedWord_of_bounded C D hclass word hordered hbounded hweight
    · rw [BoundedWord] at hbounded
      push_neg at hbounded
      obtain ⟨selected, hoverfull⟩ := hbounded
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
      have hafterOrdered : OrderedWord after := by
        have ho := hordered
        rw [hdecomp, List.append_assoc] at ho
        exact (List.pairwise_append.mp
          (List.pairwise_append.mp ho).2.1).2.1
      have hsuffixOrdered : OrderedWord suffix := by
        change (List.replicate (n - m) selected ++ after).Pairwise
          (fun a b => a ≤ b)
        rw [List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
          hafterOrdered, ?_⟩
        intro a ha b hb
        have : a = selected := List.eq_of_mem_replicate ha
        subst a
        exact (hafter b hb).le
      have hnm : m + (n - m) = n := Nat.add_sub_of_le hoverfull
      have hword : word =
          before ++ List.replicate m selected ++ suffix := by
        rw [hdecomp]
        change before ++ List.replicate n selected ++ after = _
        rw [← hnm, List.replicate_add]
        simp only [suffix, List.append_assoc]
      have ihCurrent : PsiInductionHypothesis C D hclass
          (wordExponent C D
            (before ++ List.replicate m selected ++ suffix)) := by
        intro smaller hsmallerOrdered hlt hsmallerWeight
        apply ih (wordExponent C D smaller)
        · rw [← hexponent, hword]
          exact hlt
        · exact hsmallerOrdered
        · rfl
      have hlinearOrdered : OrderedWord (before ++ [selected] ++ suffix) :=
        orderedWord_singleton_context C D selected before suffix
          hbeforeOrdered hsuffixOrdered hbefore hsuffix
      simp only [hword] at hweight ⊢
      by_cases hfive : 5 ≤
          Certificate.weight (collectionLetterWeight C D) before +
            collectionLetterWeight C D selected +
            Certificate.weight (collectionLetterWeight C D) suffix
      · simpa only [m] using
          (psi_contextualFullPower_of_boundary_five C D hclass selected
            before suffix hbeforeOrdered hbefore hsuffix hfive ihCurrent hweight)
      by_cases hfour :
          Certificate.weight (collectionLetterWeight C D) before +
            collectionLetterWeight C D selected +
            Certificate.weight (collectionLetterWeight C D) suffix = 4
      · simpa only [m] using
          (psi_contextualFullPower_of_boundary_four C D hclass selected
            before suffix hbeforeOrdered hbefore hsuffix hlinearOrdered hfour
            ihCurrent hweight)
      have hlow :
          Certificate.weight (collectionLetterWeight C D) before +
              collectionLetterWeight C D selected +
              Certificate.weight (collectionLetterWeight C D) suffix ≤ 3 := by
        omega
      cases selected with
      | x i =>
          have hout :
              Certificate.weight (collectionLetterWeight C D) before +
                Certificate.weight (collectionLetterWeight C D) suffix ≤ 2 := by
            simp [collectionLetterWeight] at hlow
            omega
          by_cases hout2 :
              Certificate.weight (collectionLetterWeight C D) before +
                Certificate.weight (collectionLetterWeight C D) suffix = 2
          · have hsplits :
                (Certificate.weight (collectionLetterWeight C D) before = 0 ∧
                  Certificate.weight (collectionLetterWeight C D) suffix = 2) ∨
                (Certificate.weight (collectionLetterWeight C D) before = 1 ∧
                  Certificate.weight (collectionLetterWeight C D) suffix = 1) ∨
                (Certificate.weight (collectionLetterWeight C D) before = 2 ∧
                  Certificate.weight (collectionLetterWeight C D) suffix = 0) := by
              omega
            rcases hsplits with hright | hmiddle | hleft
            · have hbeforeNil :=
                (weight_eq_zero_iff_nil C D before).mp hright.1
              rcases orderedWord_weight_eq_two C D suffix hsuffixOrdered hright.2 with
                hxx | hy
              · obtain ⟨j, k, hjk, hsuffixEq⟩ := hxx
                have hijLetter :
                    (BasicLetter.x i : CollectionLetter C D) ≤ .x j :=
                  hsuffix (.x j) (by simp [hsuffixEq])
                have hij : i ≤ j := by
                  change (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val ≤
                    (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val at hijLetter
                  simpa using hijLetter
                by_cases hij' : i < j
                · let q : PrimeTriple C.s := PrimeTriple.mk i j k hij' hjk
                  simpa [hbeforeNil, hsuffixEq, m, q] using
                    (psi_xFull_before_xx C D hclass q
                      (by simpa [hbeforeNil, hsuffixEq, m, q] using ihCurrent)
                      (by simpa [hbeforeNil, hsuffixEq, m, q] using hweight))
                · have hieq : i = j := le_antisymm hij (le_of_not_gt hij')
                  let q : WeakTriple C.s := WeakTriple.mk i j k hij hjk
                  have hrepeat : q.i = q.j := by simpa [q] using hieq
                  simpa [hbeforeNil, hsuffixEq, m, q] using
                    (psi_xFull_before_xx_repeat C D hclass q hrepeat
                      (by simpa [hbeforeNil, hsuffixEq, m, q] using ihCurrent)
                      (by simpa [hbeforeNil, hsuffixEq, m, q] using hweight))
              · obtain ⟨k, hsuffixEq⟩ := hy
                simpa [hbeforeNil, hsuffixEq, m] using
                  (psi_xFull_before_y C D hclass i k
                    (by simpa [hbeforeNil, hsuffixEq, m] using ihCurrent)
                    (by simpa [hbeforeNil, hsuffixEq, m] using hweight))
            · obtain ⟨j, hbeforeEq⟩ :=
                (weight_eq_one_iff_singleton_x C D before).mp hmiddle.1
              obtain ⟨k, hsuffixEq⟩ :=
                (weight_eq_one_iff_singleton_x C D suffix).mp hmiddle.2
              have hjiLetter :
                  (BasicLetter.x j : CollectionLetter C D) < .x i :=
                hbefore (.x j) (by simp [hbeforeEq])
              have hji : j < i := by
                change (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val <
                  (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val at hjiLetter
                simpa using hjiLetter
              have hikLetter :
                  (BasicLetter.x i : CollectionLetter C D) ≤ .x k :=
                hsuffix (.x k) (by simp [hsuffixEq])
              have hik : i ≤ k := by
                change (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val ≤
                  (BasicLetter.finEquiv C.s C.t C.r D.q (.x k)).val at hikLetter
                simpa using hikLetter
              let q : PrimeTriple C.s := PrimeTriple.mk j i k hji hik
              simpa [hbeforeEq, hsuffixEq, m, q] using
                (psi_xFull_between_xx C D hclass q
                  (by simpa [hbeforeEq, hsuffixEq, m, q] using ihCurrent)
                  (by simpa [hbeforeEq, hsuffixEq, m, q] using hweight))
            · have hsuffixNil :=
                (weight_eq_zero_iff_nil C D suffix).mp hleft.2
              rcases orderedWord_weight_eq_two C D before hbeforeOrdered hleft.1 with
                hxx | hy
              · obtain ⟨j, k, hjk, hbeforeEq⟩ := hxx
                have hkiLetter :
                    (BasicLetter.x k : CollectionLetter C D) < .x i :=
                  hbefore (.x k) (by simp [hbeforeEq])
                have hki : k < i := by
                  change (BasicLetter.finEquiv C.s C.t C.r D.q (.x k)).val <
                    (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val at hkiLetter
                  simpa using hkiLetter
                let q : DoublePrimeTriple C.s :=
                  DoublePrimeTriple.mk j k i hjk hki
                simpa [hbeforeEq, hsuffixNil, m, q] using
                  (psi_xFull_after_xx C D hclass q
                    (by simpa [hbeforeEq, hsuffixNil, m, q] using ihCurrent)
                    (by simpa [hbeforeEq, hsuffixNil, m, q] using hweight))
              · obtain ⟨k, hbeforeEq⟩ := hy
                have hyx : (BasicLetter.y k : CollectionLetter C D) < .x i :=
                  hbefore (.y k) (by simp [hbeforeEq])
                have hxy : (BasicLetter.x i : CollectionLetter C D) < .y k :=
                  collectionLetter_lt_of_weight_lt C D (by
                    simp [collectionLetterWeight])
                exact (not_lt_of_ge hxy.le hyx).elim
          · by_cases hout1 :
                Certificate.weight (collectionLetterWeight C D) before +
                  Certificate.weight (collectionLetterWeight C D) suffix = 1
            · have hsplits :
                  (Certificate.weight (collectionLetterWeight C D) before = 0 ∧
                    Certificate.weight (collectionLetterWeight C D) suffix = 1) ∨
                  (Certificate.weight (collectionLetterWeight C D) before = 1 ∧
                    Certificate.weight (collectionLetterWeight C D) suffix = 0) := by
                omega
              rcases hsplits with hright | hleft
              · have hbeforeNil :=
                  (weight_eq_zero_iff_nil C D before).mp hright.1
                obtain ⟨j, hsuffixEq⟩ :=
                  (weight_eq_one_iff_singleton_x C D suffix).mp hright.2
                have hijLetter :
                    (BasicLetter.x i : CollectionLetter C D) ≤ .x j :=
                  hsuffix (.x j) (by simp [hsuffixEq])
                have hij : i ≤ j := by
                  change (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val ≤
                    (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val at hijLetter
                  simpa using hijLetter
                by_cases hij' : i < j
                · simpa [hbeforeNil, hsuffixEq, m] using
                    (psi_xFull_before_x C D hclass i j hij'
                      (by simpa [hbeforeNil, hsuffixEq, m] using ihCurrent)
                      (by simpa [hbeforeNil, hsuffixEq, m] using hweight))
                · have hieq : i = j := le_antisymm hij (le_of_not_gt hij')
                  subst j
                  have hdiagWords :
                      before ++ List.replicate m (.x i) ++ suffix =
                        [.x i] ++ List.replicate (C.d i) (.x i) := by
                    simp only [hbeforeNil, hsuffixEq, List.nil_append]
                    dsimp only [m, collectionLetterModulus]
                    rw [← List.replicate_succ']
                    rfl
                  have hdiag := psi_xFull_after_same_x C D hclass i
                    (by rw [← hdiagWords]; exact ihCurrent)
                    (by rw [← hdiagWords]; exact hweight)
                  simpa only [hdiagWords] using hdiag
              · obtain ⟨j, hbeforeEq⟩ :=
                  (weight_eq_one_iff_singleton_x C D before).mp hleft.1
                have hsuffixNil :=
                  (weight_eq_zero_iff_nil C D suffix).mp hleft.2
                have hjiLetter :
                    (BasicLetter.x j : CollectionLetter C D) < .x i :=
                  hbefore (.x j) (by simp [hbeforeEq])
                have hji : j < i := by
                  change (BasicLetter.finEquiv C.s C.t C.r D.q (.x j)).val <
                    (BasicLetter.finEquiv C.s C.t C.r D.q (.x i)).val at hjiLetter
                  simpa using hjiLetter
                simpa [hbeforeEq, hsuffixNil, m] using
                  (psi_xFull_after_x C D hclass j i hji
                    (by simpa [hbeforeEq, hsuffixNil, m] using ihCurrent)
                    (by simpa [hbeforeEq, hsuffixNil, m] using hweight))
            · have hout0 :
                  Certificate.weight (collectionLetterWeight C D) before +
                    Certificate.weight (collectionLetterWeight C D) suffix = 0 := by
                omega
              have hbeforeZero :
                  Certificate.weight (collectionLetterWeight C D) before = 0 := by
                omega
              have hsuffixZero :
                  Certificate.weight (collectionLetterWeight C D) suffix = 0 := by
                omega
              have hbeforeNil :=
                (weight_eq_zero_iff_nil C D before).mp hbeforeZero
              have hsuffixNil :=
                (weight_eq_zero_iff_nil C D suffix).mp hsuffixZero
              simpa [hbeforeNil, hsuffixNil, m] using
                (psi_xFull C D hclass i
                  (by simpa [hbeforeNil, hsuffixNil, m] using hweight))
      | y k =>
          have hout :
              Certificate.weight (collectionLetterWeight C D) before +
                Certificate.weight (collectionLetterWeight C D) suffix ≤ 1 := by
            simp [collectionLetterWeight] at hlow
            omega
          by_cases hout1 :
              Certificate.weight (collectionLetterWeight C D) before +
                Certificate.weight (collectionLetterWeight C D) suffix = 1
          · have hsplits :
                (Certificate.weight (collectionLetterWeight C D) before = 0 ∧
                  Certificate.weight (collectionLetterWeight C D) suffix = 1) ∨
                (Certificate.weight (collectionLetterWeight C D) before = 1 ∧
                  Certificate.weight (collectionLetterWeight C D) suffix = 0) := by
              omega
            rcases hsplits with hright | hleft
            · have hbeforeNil :=
                (weight_eq_zero_iff_nil C D before).mp hright.1
              obtain ⟨i, hsuffixEq⟩ :=
                (weight_eq_one_iff_singleton_x C D suffix).mp hright.2
              have hyx : (BasicLetter.y k : CollectionLetter C D) ≤ .x i :=
                hsuffix (.x i) (by simp [hsuffixEq])
              have hxy : (BasicLetter.x i : CollectionLetter C D) < .y k :=
                collectionLetter_lt_of_weight_lt C D (by
                  simp [collectionLetterWeight])
              exact (not_lt_of_ge hyx hxy).elim
            · obtain ⟨i, hbeforeEq⟩ :=
                (weight_eq_one_iff_singleton_x C D before).mp hleft.1
              have hsuffixNil :=
                (weight_eq_zero_iff_nil C D suffix).mp hleft.2
              simpa [hbeforeEq, hsuffixNil, m] using
                (psi_yFull_with_x C D hclass i k
                  (by simpa [hbeforeEq, hsuffixNil, m] using ihCurrent)
                  (by simpa [hbeforeEq, hsuffixNil, m] using hweight))
          · have hout0 :
                Certificate.weight (collectionLetterWeight C D) before +
                  Certificate.weight (collectionLetterWeight C D) suffix = 0 := by
              omega
            have hbeforeZero :
                Certificate.weight (collectionLetterWeight C D) before = 0 := by
              omega
            have hsuffixZero :
                Certificate.weight (collectionLetterWeight C D) suffix = 0 := by
              omega
            have hbeforeNil :=
              (weight_eq_zero_iff_nil C D before).mp hbeforeZero
            have hsuffixNil :=
              (weight_eq_zero_iff_nil C D suffix).mp hsuffixZero
            simpa [hbeforeNil, hsuffixNil, m] using
              (psi_yFull C D hclass k
                (by simpa [hbeforeNil, hsuffixNil, m] using hweight))
      | z l =>
          have hbeforeZero :
              Certificate.weight (collectionLetterWeight C D) before = 0 := by
            simp [collectionLetterWeight] at hlow
            omega
          have hsuffixZero :
              Certificate.weight (collectionLetterWeight C D) suffix = 0 := by
            simp [collectionLetterWeight] at hlow
            omega
          have hbeforeNil :=
            (weight_eq_zero_iff_nil C D before).mp hbeforeZero
          have hsuffixNil :=
            (weight_eq_zero_iff_nil C D suffix).mp hsuffixZero
          simpa [hbeforeNil, hsuffixNil, m] using
            (psi_zFull C D hclass l
              (by simpa [hbeforeNil, hsuffixNil, m] using ihCurrent)
              (by simpa [hbeforeNil, hsuffixNil, m] using hweight))
      | central q =>
          simp [collectionLetterWeight] at hlow
          omega
  intro word hordered hweight
  exact hall (wordExponent C D word) word hordered rfl hweight

/-- H20 on representatives: every element of `I⁵`, regarded as an element
of `I³`, is annihilated by `psi`. -/
theorem psi_eq_zero_of_mem_five (hclass : gamma G 5 = ⊥)
    (z : AugPow G 3) (hz : (z : ZG G) ∈ AugPow G 5) :
    psi C D hclass z = 0 := by
  rw [← orderedWeightedSpan_eq_AugPow C D hclass (by omega : 1 ≤ 5)] at hz
  let P : ZG G → Prop := fun value =>
    value ∈ AugPow G 3 ∧
      ∀ hvalue : value ∈ AugPow G 3,
        psi C D hclass ⟨value, hvalue⟩ = 0
  have hall : ∀ value ∈ orderedWeightedSpan C D 5, P value := by
    intro value hvalue
    rw [orderedWeightedSpan] at hvalue
    refine Submodule.span_induction (p := fun value _ => P value)
      ?_ ?_ ?_ ?_ hvalue
    · intro generator hgenerator
      obtain ⟨word, hordered, hweight, rfl⟩ := hgenerator
      have hmem5 := AugPow_antitone_of_pos G (by omega : 1 ≤ 5) hweight
        (evalWord_mem_AugPow_weight C D word)
      have hmem3 := AugPow_antitone_of_pos G (by omega : 1 ≤ 3)
        (by omega : 3 ≤ 5) hmem5
      refine ⟨hmem3, ?_⟩
      intro hmem3'
      have harg :
          (⟨Certificate.evalWord
              (fun l => delta G (collectionLetterValue C D l)) word,
              hmem3'⟩ : AugPow G 3) =
            orderedWordI3 C D word (by omega) := by
        apply Subtype.ext
        rfl
      rw [harg, psi_orderedWord C D hclass word hordered,
        expectedWord_eq_zero_of_weight_ge_five C D word hweight]
    · refine ⟨Submodule.zero_mem _, ?_⟩
      intro hzero
      have harg : (⟨0, hzero⟩ : AugPow G 3) = 0 := by
        apply Subtype.ext
        rfl
      rw [harg, map_zero]
    · intro x y _ _ hx hy
      refine ⟨Submodule.add_mem _ hx.1 hy.1, ?_⟩
      intro hxy
      have harg : (⟨x + y, hxy⟩ : AugPow G 3) =
          (⟨x, hx.1⟩ : AugPow G 3) + ⟨y, hy.1⟩ := by
        apply Subtype.ext
        rfl
      rw [harg, map_add, hx.2, hy.2, add_zero]
    · intro a x _ hx
      refine ⟨Submodule.smul_mem _ a hx.1, ?_⟩
      intro hax
      have harg : (⟨a • x, hax⟩ : AugPow G 3) =
          a • (⟨x, hx.1⟩ : AugPow G 3) := by
        apply Subtype.ext
        rfl
      rw [harg, map_zsmul, hx.2, smul_zero]
  exact (hall z hz).2 z.property

/-- H20 in the form required by the quotient universal property. -/
theorem I5InI3_le_ker_psi (hclass : gamma G 5 = ⊥) :
    I5InI3 G ≤ LinearMap.ker (psi C D hclass) := by
  intro z hz
  rw [LinearMap.mem_ker]
  exact psi_eq_zero_of_mem_five C D hclass z hz

/-- The candidate inverse descended from `I³` to `I³/I⁵`. -/
noncomputable def descendedPsi (hclass : gamma G 5 = ⊥) :
    AugQuotient35 G →ₗ[ℤ] PresentationQuotient C D :=
  (I5InI3 G).liftQ (psi C D hclass) (I5InI3_le_ker_psi C D hclass)

@[simp]
theorem descendedPsi_mkQ (hclass : gamma G 5 = ⊥) (z : AugPow G 3) :
    descendedPsi C D hclass ((I5InI3 G).mkQ z) = psi C D hclass z := by
  rfl

end CyclicCoordinates

end Tahara
