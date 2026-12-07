import Tahara.Collection

/-!
# Exact finite collection from local commutator certificates

This module completes the generic algebraic core of B13--B16.  A local
commutator is supplied as a finite word certificate whose letters are later
than the active letter and whose weight is at least the sum of the two input
weights.  No group-specific normal-form claim is assumed here.
-/

namespace Tahara

open Certificate

variable {G Letter : Type*} [Group G]
variable [Fintype Letter] [LinearOrder Letter]

/-- Replace the group-valued correction `q` in the five-term interchange
identity by a literal certificate over the chosen finite alphabet. -/
def expandedInterchangeCert (active later : Letter)
    (correction : Certificate.Cert Letter) : Certificate.Cert Letter :=
  [(1, [active, later])] ++
    correction ++
    Certificate.context [later] [] correction ++
    Certificate.context [active] [] correction ++
    Certificate.context [active, later] [] correction

theorem eval_expandedInterchangeCert (letterValue : Letter → G)
    (active later : Letter) (correction : Certificate.Cert Letter)
    (hcorrection : Certificate.eval (fun l => delta G (letterValue l)) correction =
      delta G (commR (letterValue later) (letterValue active))) :
    Certificate.eval (fun l => delta G (letterValue l))
        (expandedInterchangeCert active later correction) =
      delta G (letterValue later) * delta G (letterValue active) := by
  rw [delta_interchange]
  simp only [expandedInterchangeCert, Certificate.eval_append,
    Certificate.eval_cons, Certificate.eval_nil,
    Certificate.evalWord_cons, Certificate.evalWord_nil,
    Certificate.eval_context]
  rw [hcorrection]
  simp

/-- Every correction word uses letters strictly later than the active
letter. -/
def LaterThan (active : Letter) (word : List Letter) : Prop :=
  ∀ l ∈ word, active < l

/-- Normal form for one collection stage: a prefix of active letters followed
by letters strictly later than the active one. -/
def ActiveNormal (active : Letter) (word : List Letter) : Prop :=
  ∃ n tail, word = List.replicate n active ++ tail ∧ LaterThan active tail

/-- All input letters lie in the not-yet-collected suffix of the alphabet. -/
def AtLeast (active : Letter) (word : List Letter) : Prop :=
  ∀ l ∈ word, active ≤ l

theorem laterThan_not_mem {active : Letter} {word : List Letter}
    (h : LaterThan active word) : active ∉ word := by
  intro hmem
  exact (lt_irrefl active) (h active hmem)

theorem activeNormal_atLeast {active : Letter} {word : List Letter}
    (h : ActiveNormal active word) : AtLeast active word := by
  rcases h with ⟨n, tail, rfl, htail⟩
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · have : l = active := List.eq_of_mem_replicate hl
    subst l
    exact le_rfl
  · exact (htail l hl).le

/-- The expanded five-branch certificate has the exact local input weight. -/
theorem minWeight_expandedInterchangeCert
    (letterWeight : Letter → ℕ) (active later : Letter)
    (correction : Certificate.Cert Letter)
    (hcorrection : Certificate.MinWeight letterWeight
      (letterWeight later + letterWeight active) correction) :
    Certificate.MinWeight letterWeight
      (letterWeight later + letterWeight active)
      (expandedInterchangeCert active later correction) := by
  intro term hterm
  simp only [expandedInterchangeCert] at hterm
  rcases List.mem_append.mp hterm with hterm | hbaq
  rcases List.mem_append.mp hterm with hterm | hbq
  rcases List.mem_append.mp hterm with hterm | haq
  rcases List.mem_append.mp hterm with hswap | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hswap
    subst term
    simp [Certificate.weight, Nat.add_comm]
  · exact hcorrection term hq
  · have ht := (Certificate.minWeight_context letterWeight [later] []
      hcorrection) term haq
    exact (by omega : letterWeight later + letterWeight active ≤
      Certificate.weight letterWeight [later] +
        (letterWeight later + letterWeight active) +
          Certificate.weight letterWeight []).trans ht
  · have ht := (Certificate.minWeight_context letterWeight [active] []
      hcorrection) term hbq
    exact (by omega : letterWeight later + letterWeight active ≤
      Certificate.weight letterWeight [active] +
        (letterWeight later + letterWeight active) +
          Certificate.weight letterWeight []).trans ht
  · have ht := (Certificate.minWeight_context letterWeight [active, later] []
      hcorrection) term hbaq
    exact (by omega : letterWeight later + letterWeight active ≤
      Certificate.weight letterWeight [active, later] +
        (letterWeight later + letterWeight active) +
          Certificate.weight letterWeight []).trans ht

theorem allWords_expandedInterchangeCert_atLeast
    (active later : Letter) (hlt : active < later)
    (correction : Certificate.Cert Letter)
    (hlater : Certificate.AllWords (LaterThan active) correction) :
    Certificate.AllWords (AtLeast active)
      (expandedInterchangeCert active later correction) := by
  intro term hterm l hl
  simp only [expandedInterchangeCert] at hterm
  rcases List.mem_append.mp hterm with hterm | hbaq
  rcases List.mem_append.mp hterm with hterm | hbq
  rcases List.mem_append.mp hterm with hterm | haq
  rcases List.mem_append.mp hterm with hswap | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hswap
    subst term
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact le_rfl
    · exact hlt.le
  · exact (hlater term hq l hl).le
  · rcases List.mem_map.mp haq with ⟨source, hsource, rfl⟩
    simp only [List.append_nil] at hl
    rcases List.mem_append.mp hl with hl | hl
    · have : l = later := by simpa using hl
      subst l
      exact hlt.le
    · exact (hlater source hsource l hl).le
  · rcases List.mem_map.mp hbq with ⟨source, hsource, rfl⟩
    simp only [List.append_nil] at hl
    rcases List.mem_append.mp hl with hl | hl
    · have : l = active := by simpa using hl
      subst l
      exact le_rfl
    · exact (hlater source hsource l hl).le
  · rcases List.mem_map.mp hbaq with ⟨source, hsource, rfl⟩
    simp only [List.append_nil] at hl
    rcases List.mem_append.mp hl with hl | hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact le_rfl
      · exact hlt.le
    · exact (hlater source hsource l hl).le

/-- Every one of the five contextual interchange branches is a strictly
smaller collector call. -/
theorem allWords_context_expandedInterchange_LT
    (active later : Letter) (hlt : active < later)
    {u v : List Letter} (hu : active ∉ u)
    (correction : Certificate.Cert Letter)
    (hlater : Certificate.AllWords (LaterThan active) correction) :
    Certificate.AllWords
      (fun word => CollectionCall.LT active word
        (u ++ later :: active :: v))
      (Certificate.context u v
        (expandedInterchangeCert active later correction)) := by
  intro output houtput
  rcases List.mem_map.mp houtput with ⟨source, hsource, rfl⟩
  simp only [expandedInterchangeCert] at hsource
  rcases List.mem_append.mp hsource with hsource | hbaq
  rcases List.mem_append.mp hsource with hsource | hbq
  rcases List.mem_append.mp hsource with hsource | haq
  rcases List.mem_append.mp hsource with hswap | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hswap
    subst source
    simpa [Certificate.context, List.append_assoc] using
      CollectionCall.swapped active later hu (ne_of_gt hlt)
  · have hnot := laterThan_not_mem (hlater source hq)
    simpa [Certificate.context, List.append_assoc] using
      CollectionCall.drop_to_correction active later hu (ne_of_gt hlt) hnot
  · rcases List.mem_map.mp haq with ⟨qterm, hqterm, rfl⟩
    have hnot := laterThan_not_mem (hlater qterm hqterm)
    simpa [Certificate.context, List.append_assoc] using
      CollectionCall.drop_after_i active later hu (ne_of_gt hlt) hnot
  · rcases List.mem_map.mp hbq with ⟨qterm, hqterm, rfl⟩
    have hnot := laterThan_not_mem (hlater qterm hqterm)
    simpa [Certificate.context, List.append_assoc] using
      CollectionCall.retain_with_correction active later hu (ne_of_gt hlt) hnot
  · rcases List.mem_map.mp hbaq with ⟨qterm, hqterm, rfl⟩
    have hnot := laterThan_not_mem (hlater qterm hqterm)
    simpa [Certificate.context, List.append_assoc] using
      CollectionCall.retain_i_with_correction active later hu
        (ne_of_gt hlt) hnot

theorem atLeast_append {active : Letter} {left right : List Letter}
    (hleft : AtLeast active left) (hright : AtLeast active right) :
    AtLeast active (left ++ right) := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact hleft l hl
  · exact hright l hl

theorem allWords_context_atLeast {active : Letter}
    {left right : List Letter} {cert : Certificate.Cert Letter}
    (hleft : AtLeast active left) (hright : AtLeast active right)
    (hcert : Certificate.AllWords (AtLeast active) cert) :
    Certificate.AllWords (AtLeast active)
      (Certificate.context left right cert) := by
  intro output houtput
  rcases List.mem_map.mp houtput with ⟨source, hsource, rfl⟩
  exact atLeast_append (atLeast_append hleft (hcert source hsource)) hright

theorem minWeight_context_expandedInterchangeCert
    (letterWeight : Letter → ℕ) (active later : Letter)
    {u v : List Letter} (correction : Certificate.Cert Letter)
    (hcorrection : Certificate.MinWeight letterWeight
      (letterWeight later + letterWeight active) correction) :
    Certificate.MinWeight letterWeight
      (Certificate.weight letterWeight (u ++ later :: active :: v))
      (Certificate.context u v
        (expandedInterchangeCert active later correction)) := by
  have hlocal := minWeight_expandedInterchangeCert
    letterWeight active later correction hcorrection
  have hcontext := Certificate.minWeight_context letterWeight u v hlocal
  intro term hterm
  have ht := hcontext term hterm
  simpa [Certificate.weight_append, Certificate.weight, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using ht

theorem prodLex_fst_le {left right : ℕ × ℕ}
    (h : Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)
      left right) :
    left.1 ≤ right.1 := by
  cases h with
  | left _ _ hlt => exact hlt.le
  | right _ _ => exact le_rfl

theorem count_le_of_collectionCall_LT (active : Letter)
    {smaller word : List Letter} (h : CollectionCall.LT active smaller word) :
    smaller.count active ≤ word.count active := by
  change Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)
    (smaller.count active, CollectionCall.prefixBefore active smaller)
    (word.count active, CollectionCall.prefixBefore active word) at h
  exact prodLex_fst_le h

/-- The four simultaneous outputs of a one-letter collection stage. -/
structure ActiveCollection (letterValue : Letter → G)
    (letterWeight : Letter → ℕ) (active : Letter)
    (input : List Letter) where
  cert : Certificate.Cert Letter
  eval_eq : Certificate.eval (fun l => delta G (letterValue l)) cert =
    Certificate.evalWord (fun l => delta G (letterValue l)) input
  normal : Certificate.AllWords (ActiveNormal active) cert
  minWeight : Certificate.MinWeight letterWeight
    (Certificate.weight letterWeight input) cert
  count_le : Certificate.AllWords
    (fun output => output.count active ≤ input.count active) cert

/-- B13--B14, in generic form.  The proof is a well-founded induction on
the checked collector-call relation; the local commutator certificate is the
only algebraic input. -/
theorem exists_activeCollection
    (letterValue : Letter → G) (letterWeight : Letter → ℕ)
    (active : Letter)
    (correction : ∀ later, active < later → Certificate.Cert Letter)
    (correction_eval : ∀ later (h : active < later),
      Certificate.eval (fun l => delta G (letterValue l))
          (correction later h) =
        delta G (commR (letterValue later) (letterValue active)))
    (correction_later : ∀ later (h : active < later),
      Certificate.AllWords (LaterThan active) (correction later h))
    (correction_weight : ∀ later (h : active < later),
      Certificate.MinWeight letterWeight
        (letterWeight later + letterWeight active) (correction later h)) :
    ∀ input, AtLeast active input →
      Nonempty (ActiveCollection letterValue letterWeight active input) := by
  classical
  apply CollectionCall.induction active
    (P := fun input => AtLeast active input →
      Nonempty (ActiveCollection letterValue letterWeight active input))
  intro input ih hinput
  by_cases hmem : active ∈ input
  · cases input with
    | nil => simp at hmem
    | cons head tail =>
      by_cases hhead : head = active
      · subst head
        have htail : AtLeast active tail := by
          intro l hl
          exact hinput l (by simp [hl])
        obtain ⟨tailResult⟩ := ih tail
          (CollectionCall.leading_suffix active tail) htail
        let cert := Certificate.context [active] [] tailResult.cert
        refine ⟨{
          cert := cert
          eval_eq := ?_
          normal := ?_
          minWeight := ?_
          count_le := ?_
        }⟩
        · simp only [cert, Certificate.eval_context]
          rw [tailResult.eval_eq]
          simp [Certificate.evalWord]
        · intro output houtput
          rcases List.mem_map.mp houtput with ⟨source, hsource, rfl⟩
          rcases tailResult.normal source hsource with
            ⟨n, later, hsourceWord, hlater⟩
          refine ⟨n + 1, later, ?_, hlater⟩
          simp [hsourceWord, List.replicate_succ]
        · have hctx := Certificate.minWeight_context letterWeight
            [active] [] tailResult.minWeight
          intro term hterm
          have ht := hctx term hterm
          simpa [cert, Certificate.weight, Certificate.weight_append,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
        · intro output houtput
          rcases List.mem_map.mp houtput with ⟨source, hsource, rfl⟩
          have hs := tailResult.count_le source hsource
          simpa [cert, Certificate.context] using Nat.succ_le_succ hs
      · rcases CollectionCall.located_letter_gt active head tail hmem hhead
          hinput with ⟨u, later, v, hu, hlt, hword⟩
        rw [hword] at hinput ih ⊢
        let localCorrection := correction later hlt
        let stepCert := Certificate.context u v
          (expandedInterchangeCert active later localCorrection)
        have hstepLT : Certificate.AllWords
            (fun word => CollectionCall.LT active word
              (u ++ later :: active :: v)) stepCert := by
          exact allWords_context_expandedInterchange_LT active later hlt hu
            localCorrection (correction_later later hlt)
        have hstepAtLeast : Certificate.AllWords (AtLeast active) stepCert := by
          have huAt : AtLeast active u := by
            intro l hl
            exact hinput l (by simp [hl])
          have hvAt : AtLeast active v := by
            intro l hl
            exact hinput l (by simp [hl])
          apply allWords_context_atLeast huAt hvAt
          exact allWords_expandedInterchangeCert_atLeast active later hlt
            localCorrection (correction_later later hlt)
        let replacement : List Letter → Certificate.Cert Letter := fun word =>
          if hw : AtLeast active word ∧
              CollectionCall.LT active word (u ++ later :: active :: v) then
            (Classical.choice (ih word hw.2 hw.1)).cert
          else []
        let cert := Certificate.bind stepCert replacement
        refine ⟨{
          cert := cert
          eval_eq := ?_
          normal := ?_
          minWeight := ?_
          count_le := ?_
        }⟩
        · dsimp only [cert]
          rw [Certificate.eval_bind]
          · dsimp only [stepCert]
            rw [Certificate.eval_context,
              eval_expandedInterchangeCert letterValue active later
                localCorrection (correction_eval later hlt)]
            simp [Certificate.evalWord, List.map_append, List.prod_append,
              mul_assoc]
          · intro term hterm
            have hw : AtLeast active term.2 ∧
                CollectionCall.LT active term.2
                  (u ++ later :: active :: v) :=
              ⟨hstepAtLeast term hterm, hstepLT term hterm⟩
            simp only [replacement, dif_pos hw]
            exact (Classical.choice (ih term.2 hw.2 hw.1)).eval_eq
        · change Certificate.AllWords (ActiveNormal active)
            (Certificate.bind stepCert replacement)
          apply Certificate.allWords_bind (P := ActiveNormal active)
            stepCert replacement
          intro term hterm
          have hw : AtLeast active term.2 ∧
              CollectionCall.LT active term.2
                (u ++ later :: active :: v) :=
            ⟨hstepAtLeast term hterm, hstepLT term hterm⟩
          simp only [replacement, dif_pos hw]
          exact (Classical.choice (ih term.2 hw.2 hw.1)).normal
        · change Certificate.MinWeight letterWeight
            (Certificate.weight letterWeight (u ++ later :: active :: v))
            (Certificate.bind stepCert replacement)
          apply Certificate.minWeight_bind letterWeight stepCert replacement
          · exact minWeight_context_expandedInterchangeCert
              letterWeight active later localCorrection
                (correction_weight later hlt)
          · intro term hterm
            have hw : AtLeast active term.2 ∧
                CollectionCall.LT active term.2
                  (u ++ later :: active :: v) :=
              ⟨hstepAtLeast term hterm, hstepLT term hterm⟩
            simp only [replacement, dif_pos hw]
            exact (Classical.choice (ih term.2 hw.2 hw.1)).minWeight
        · change Certificate.AllWords
            (fun output => output.count active ≤
              (u ++ later :: active :: v).count active)
            (Certificate.bind stepCert replacement)
          apply Certificate.allWords_bind
            (P := fun output => output.count active ≤
              (u ++ later :: active :: v).count active)
            stepCert replacement
          intro term hterm output houtput
          have hw : AtLeast active term.2 ∧
              CollectionCall.LT active term.2
                (u ++ later :: active :: v) :=
            ⟨hstepAtLeast term hterm, hstepLT term hterm⟩
          have hchosen :=
            (Classical.choice (ih term.2 hw.2 hw.1)).count_le output
          have hout : output ∈
              (Classical.choice (ih term.2 hw.2 hw.1)).cert := by
            simpa only [replacement, dif_pos hw] using houtput
          exact (hchosen hout).trans (count_le_of_collectionCall_LT active hw.2)
  · let cert : Certificate.Cert Letter := [(1, input)]
    refine ⟨{
      cert := cert
      eval_eq := by simp [cert]
      normal := ?_
      minWeight := ?_
      count_le := ?_
    }⟩
    · intro term hterm
      simp only [cert, List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      refine ⟨0, input, by simp, ?_⟩
      intro l hl
      have hne : active ≠ l := by
        intro h
        apply hmem
        simpa [h] using hl
      exact lt_of_le_of_ne (hinput l hl) hne
    · intro term hterm
      simp only [cert, List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      exact le_rfl
    · intro term hterm
      simp only [cert, List.mem_cons, List.not_mem_nil, or_false] at hterm
      subst term
      exact le_rfl

/-! ## Iteration over a finite ordered alphabet -/

/-- Every letter of a word belongs to the indicated finite stage. -/
def LettersIn (letters : List Letter) (word : List Letter) : Prop :=
  ∀ l ∈ word, l ∈ letters

/-- The usual nondecreasing word condition. -/
def OrderedWord (word : List Letter) : Prop :=
  word.Pairwise (fun a b => a ≤ b)

/-- A list of remaining letters contains every letter above each of its
members.  This invariant is inherited by its tail. -/
def UpwardClosed (letters : List Letter) : Prop :=
  ∀ ⦃a⦄, a ∈ letters → ∀ ⦃b⦄, a ≤ b → b ∈ letters

theorem head_le_of_mem_of_pairwise {active : Letter} {rest : List Letter}
    (hsorted : (active :: rest).Pairwise (fun a b => a ≤ b))
    {l : Letter} (hl : l ∈ active :: rest) : active ≤ l := by
  rcases List.mem_cons.mp hl with h | hl
  · subst l
    exact le_rfl
  · exact (List.pairwise_cons.mp hsorted).1 l hl

theorem upwardClosed_tail {active : Letter} {rest : List Letter}
    (hsorted : (active :: rest).Pairwise (fun a b => a ≤ b))
    (hnodup : (active :: rest).Nodup)
    (hupper : UpwardClosed (active :: rest)) :
    UpwardClosed rest := by
  intro a ha b hab
  have hal : a ∈ active :: rest := by simp [ha]
  have hbl : b ∈ active :: rest := hupper hal hab
  rcases List.mem_cons.mp hbl with hba | hbrest
  · subst b
    have haa : active ≤ a :=
      (List.pairwise_cons.mp hsorted).1 a ha
    have hne : active ≠ a := by
      exact fun h => (List.nodup_cons.mp hnodup).1 (h ▸ ha)
    exact False.elim ((not_lt_of_ge hab) (lt_of_le_of_ne haa hne))
  · exact hbrest

/-- Output package for a completed finite-alphabet collection.  The support
field is retained so that collection can be iterated through a tail of the
alphabet. -/
structure OrderedCollection (letters : List Letter)
    (letterValue : Letter → G) (letterWeight : Letter → ℕ)
    (input : List Letter) where
  cert : Certificate.Cert Letter
  eval_eq : Certificate.eval (fun l => delta G (letterValue l)) cert =
    Certificate.evalWord (fun l => delta G (letterValue l)) input
  ordered : Certificate.AllWords OrderedWord cert
  minWeight : Certificate.MinWeight letterWeight
    (Certificate.weight letterWeight input) cert
  supported : Certificate.AllWords (LettersIn letters) cert

/-- B15--B16 for an explicit upward-closed ordered list of remaining
letters. -/
theorem exists_orderedCollection_of_list
    (letterValue : Letter → G) (letterWeight : Letter → ℕ)
    (correction : ∀ active later, active < later → Certificate.Cert Letter)
    (correction_eval : ∀ active later (h : active < later),
      Certificate.eval (fun l => delta G (letterValue l))
          (correction active later h) =
        delta G (commR (letterValue later) (letterValue active)))
    (correction_later : ∀ active later (h : active < later),
      Certificate.AllWords (LaterThan active) (correction active later h))
    (correction_weight : ∀ active later (h : active < later),
      Certificate.MinWeight letterWeight
        (letterWeight later + letterWeight active)
        (correction active later h)) :
    ∀ letters,
      letters.Pairwise (fun a b => a ≤ b) →
      letters.Nodup → UpwardClosed letters →
      ∀ input, LettersIn letters input →
        Nonempty (OrderedCollection letters letterValue letterWeight input) := by
  classical
  intro letters
  induction letters with
  | nil =>
      intro _ _ _ input hinput
      have hnil : input = [] := by
        cases input with
        | nil => rfl
        | cons head tail =>
            exact False.elim (by simpa using hinput head (by simp))
      subst input
      refine ⟨{
        cert := [(1, [])]
        eval_eq := by simp
        ordered := ?_
        minWeight := ?_
        supported := ?_
      }⟩
      · intro term hterm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
        subst term
        simp [OrderedWord]
      · intro term hterm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
        subst term
        exact le_rfl
      · intro term hterm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
        subst term
        intro l hl
        simp at hl
  | cons active rest ih =>
      intro hsorted hnodup hupper input hinput
      have hinputAtLeast : AtLeast active input := by
        intro l hl
        exact head_le_of_mem_of_pairwise hsorted (hinput l hl)
      obtain ⟨first⟩ := exists_activeCollection letterValue letterWeight active
        (correction active)
        (correction_eval active)
        (correction_later active)
        (correction_weight active)
        input hinputAtLeast
      have hrestSorted : rest.Pairwise (fun a b => a ≤ b) :=
        (List.pairwise_cons.mp hsorted).2
      have hrestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hrestUpper : UpwardClosed rest :=
        upwardClosed_tail hsorted hnodup hupper
      let finish : ∀ word, ActiveNormal active word →
          OrderedCollection (active :: rest) letterValue letterWeight word :=
        fun word hnormal => by
          let n := hnormal.choose
          let tail := hnormal.choose_spec.choose
          have hword : word = List.replicate n active ++ tail :=
            hnormal.choose_spec.choose_spec.1
          have hlater : LaterThan active tail :=
            hnormal.choose_spec.choose_spec.2
          have htailIn : LettersIn rest tail := by
            intro l hl
            have hall : l ∈ active :: rest :=
              hupper (by simp) (hlater l hl).le
            rcases List.mem_cons.mp hall with hla | hlrest
            · subst l
              exact False.elim ((lt_irrefl active) (hlater active hl))
            · exact hlrest
          let tailResult := Classical.choice
            (ih hrestSorted hrestNodup hrestUpper tail htailIn)
          let lead := List.replicate n active
          let cert := Certificate.context lead [] tailResult.cert
          exact {
            cert := cert
            eval_eq := by
              simp only [cert, Certificate.eval_context]
              rw [tailResult.eval_eq]
              rw [hword]
              simp [lead, Certificate.evalWord, List.map_append,
                List.prod_append]
            ordered := by
              intro output houtput
              rcases List.mem_map.mp houtput with
                ⟨source, hsource, rfl⟩
              simp only [List.append_nil]
              change (lead ++ source.2).Pairwise (fun a b => a ≤ b)
              rw [List.pairwise_append]
              refine ⟨?_, tailResult.ordered source hsource, ?_⟩
              · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
              · intro a ha b hb
                have haeq : a = active := List.eq_of_mem_replicate ha
                subst a
                exact head_le_of_mem_of_pairwise hsorted
                  (by simp [tailResult.supported source hsource b hb])
            minWeight := by
              have hctx := Certificate.minWeight_context letterWeight
                lead [] tailResult.minWeight
              intro term hterm
              have ht := hctx term hterm
              rw [hword]
              simpa [cert, lead, Certificate.weight_append] using ht
            supported := by
              intro output houtput l hl
              rcases List.mem_map.mp houtput with
                ⟨source, hsource, rfl⟩
              simp only [List.append_nil] at hl
              rcases List.mem_append.mp hl with hl | hl
              · have : l = active := List.eq_of_mem_replicate hl
                simp [this]
              · exact by simp [tailResult.supported source hsource l hl]
          }
      let replacement : List Letter → Certificate.Cert Letter := fun word =>
        if hnormal : ActiveNormal active word then
          (finish word hnormal).cert
        else []
      let cert := Certificate.bind first.cert replacement
      refine ⟨{
        cert := cert
        eval_eq := ?_
        ordered := ?_
        minWeight := ?_
        supported := ?_
      }⟩
      · dsimp only [cert]
        rw [Certificate.eval_bind]
        · exact first.eval_eq
        · intro term hterm
          have hnormal := first.normal term hterm
          simp only [replacement, dif_pos hnormal]
          exact (finish term.2 hnormal).eval_eq
      · change Certificate.AllWords OrderedWord
          (Certificate.bind first.cert replacement)
        apply Certificate.allWords_bind (P := OrderedWord)
          first.cert replacement
        intro term hterm
        have hnormal := first.normal term hterm
        simpa only [replacement, dif_pos hnormal] using
          (finish term.2 hnormal).ordered
      · change Certificate.MinWeight letterWeight
          (Certificate.weight letterWeight input)
          (Certificate.bind first.cert replacement)
        apply Certificate.minWeight_bind letterWeight first.cert replacement
          first.minWeight
        intro term hterm
        have hnormal := first.normal term hterm
        simpa only [replacement, dif_pos hnormal] using
          (finish term.2 hnormal).minWeight
      · change Certificate.AllWords (LettersIn (active :: rest))
          (Certificate.bind first.cert replacement)
        apply Certificate.allWords_bind
          (P := LettersIn (active :: rest)) first.cert replacement
        intro term hterm
        have hnormal := first.normal term hterm
        simpa only [replacement, dif_pos hnormal] using
          (finish term.2 hnormal).supported

/-- B16: collection over the sorted list of every letter of a finite linear
order. -/
theorem exists_orderedCollection
    (letterValue : Letter → G) (letterWeight : Letter → ℕ)
    (correction : ∀ active later, active < later → Certificate.Cert Letter)
    (correction_eval : ∀ active later (h : active < later),
      Certificate.eval (fun l => delta G (letterValue l))
          (correction active later h) =
        delta G (commR (letterValue later) (letterValue active)))
    (correction_later : ∀ active later (h : active < later),
      Certificate.AllWords (LaterThan active) (correction active later h))
    (correction_weight : ∀ active later (h : active < later),
      Certificate.MinWeight letterWeight
        (letterWeight later + letterWeight active)
        (correction active later h))
    (input : List Letter) :
    Nonempty (OrderedCollection (Finset.univ.sort (fun a b : Letter => a ≤ b))
      letterValue letterWeight input) := by
  classical
  let letters := Finset.univ.sort (fun a b : Letter => a ≤ b)
  apply exists_orderedCollection_of_list letterValue letterWeight correction
    correction_eval correction_later correction_weight letters
  · exact Finset.sort_sorted (fun a b : Letter => a ≤ b) Finset.univ
  · exact Finset.sort_nodup (fun a b : Letter => a ≤ b) Finset.univ
  · intro a ha b hab
    simp only [letters, Finset.mem_sort, Finset.mem_univ]
  · intro l hl
    simp only [letters, Finset.mem_sort, Finset.mem_univ]

/-- A completed collection beginning at a specified least active letter,
retaining the one-stage bound on that letter's multiplicity. -/
structure InitialOrderedCollection (letters : List Letter)
    (letterValue : Letter → G) (letterWeight : Letter → ℕ)
    (active : Letter) (input : List Letter) extends
    OrderedCollection letters letterValue letterWeight input where
  count_le : Certificate.AllWords
    (fun output => output.count active ≤ input.count active) cert

/-- B14--B16 with the multiplicity bound for the least remaining letter
kept in the final output. -/
theorem exists_initialOrderedCollection_of_list
    (letterValue : Letter → G) (letterWeight : Letter → ℕ)
    (correction : ∀ active later, active < later → Certificate.Cert Letter)
    (correction_eval : ∀ active later (h : active < later),
      Certificate.eval (fun l => delta G (letterValue l))
          (correction active later h) =
        delta G (commR (letterValue later) (letterValue active)))
    (correction_later : ∀ active later (h : active < later),
      Certificate.AllWords (LaterThan active) (correction active later h))
    (correction_weight : ∀ active later (h : active < later),
      Certificate.MinWeight letterWeight
        (letterWeight later + letterWeight active)
        (correction active later h))
    (active : Letter) (rest : List Letter)
    (hsorted : (active :: rest).Pairwise (fun a b => a ≤ b))
    (hnodup : (active :: rest).Nodup)
    (hupper : UpwardClosed (active :: rest))
    (input : List Letter) (hinput : LettersIn (active :: rest) input) :
    Nonempty (InitialOrderedCollection (active :: rest)
      letterValue letterWeight active input) := by
  classical
  have hinputAtLeast : AtLeast active input := by
    intro l hl
    exact head_le_of_mem_of_pairwise hsorted (hinput l hl)
  obtain ⟨first⟩ := exists_activeCollection letterValue letterWeight active
    (correction active) (correction_eval active) (correction_later active)
    (correction_weight active) input hinputAtLeast
  have hrestSorted : rest.Pairwise (fun a b => a ≤ b) :=
    (List.pairwise_cons.mp hsorted).2
  have hrestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
  have hactiveNotRest : active ∉ rest := (List.nodup_cons.mp hnodup).1
  have hrestUpper : UpwardClosed rest :=
    upwardClosed_tail hsorted hnodup hupper
  let finish : ∀ word, ActiveNormal active word →
      InitialOrderedCollection (active :: rest)
        letterValue letterWeight active word := fun word hnormal => by
    let n := hnormal.choose
    let tail := hnormal.choose_spec.choose
    have hword : word = List.replicate n active ++ tail :=
      hnormal.choose_spec.choose_spec.1
    have hlater : LaterThan active tail :=
      hnormal.choose_spec.choose_spec.2
    have htailIn : LettersIn rest tail := by
      intro l hl
      have hall : l ∈ active :: rest :=
        hupper (by simp) (hlater l hl).le
      rcases List.mem_cons.mp hall with hla | hlrest
      · subst l
        exact False.elim ((lt_irrefl active) (hlater active hl))
      · exact hlrest
    let tailResult := Classical.choice
      (exists_orderedCollection_of_list letterValue letterWeight correction
        correction_eval correction_later correction_weight rest hrestSorted
        hrestNodup hrestUpper tail htailIn)
    let lead := List.replicate n active
    let cert := Certificate.context lead [] tailResult.cert
    have hsourceCount : word.count active = n := by
      rw [hword, List.count_append]
      have htailZero : tail.count active = 0 :=
        List.count_eq_zero.mpr (laterThan_not_mem hlater)
      simp [htailZero]
    exact {
      cert := cert
      eval_eq := by
        simp only [cert, Certificate.eval_context]
        rw [tailResult.eval_eq, hword]
        simp [lead, Certificate.evalWord, List.map_append, List.prod_append]
      ordered := by
        intro output houtput
        rcases List.mem_map.mp houtput with ⟨source, hsource, rfl⟩
        simp only [List.append_nil]
        change (lead ++ source.2).Pairwise (fun a b => a ≤ b)
        rw [List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
          tailResult.ordered source hsource, ?_⟩
        intro a ha b hb
        have haeq : a = active := List.eq_of_mem_replicate ha
        subst a
        exact head_le_of_mem_of_pairwise hsorted
          (List.mem_cons_of_mem _ (tailResult.supported source hsource b hb))
      minWeight := by
        have hctx := Certificate.minWeight_context letterWeight
          lead [] tailResult.minWeight
        intro term hterm
        have ht := hctx term hterm
        rw [hword]
        simpa [cert, lead, Certificate.weight_append] using ht
      supported := by
        intro output houtput l hl
        rcases List.mem_map.mp houtput with ⟨source, hsource, rfl⟩
        simp only [List.append_nil] at hl
        rcases List.mem_append.mp hl with hl | hl
        · have : l = active := List.eq_of_mem_replicate hl
          simp [this]
        · exact List.mem_cons_of_mem _
            (tailResult.supported source hsource l hl)
      count_le := by
        intro output houtput
        rcases List.mem_map.mp houtput with ⟨source, hsource, rfl⟩
        have htailZero : source.2.count active = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          exact hactiveNotRest
            (tailResult.supported source hsource active hmem)
        simp only [List.append_nil, List.count_append]
        rw [hsourceCount]
        simp [lead, htailZero]
    }
  let replacement : List Letter → Certificate.Cert Letter := fun word =>
    if hnormal : ActiveNormal active word then (finish word hnormal).cert else []
  let cert := Certificate.bind first.cert replacement
  refine ⟨{
    cert := cert
    eval_eq := ?_
    ordered := ?_
    minWeight := ?_
    supported := ?_
    count_le := ?_
  }⟩
  · dsimp only [cert]
    rw [Certificate.eval_bind]
    · exact first.eval_eq
    · intro term hterm
      have hnormal := first.normal term hterm
      simp only [replacement, dif_pos hnormal]
      exact (finish term.2 hnormal).eval_eq
  · change Certificate.AllWords OrderedWord
      (Certificate.bind first.cert replacement)
    apply Certificate.allWords_bind (P := OrderedWord) first.cert replacement
    intro term hterm
    have hnormal := first.normal term hterm
    simpa only [replacement, dif_pos hnormal] using
      (finish term.2 hnormal).ordered
  · change Certificate.MinWeight letterWeight
      (Certificate.weight letterWeight input)
      (Certificate.bind first.cert replacement)
    apply Certificate.minWeight_bind letterWeight first.cert replacement
      first.minWeight
    intro term hterm
    have hnormal := first.normal term hterm
    simpa only [replacement, dif_pos hnormal] using
      (finish term.2 hnormal).minWeight
  · change Certificate.AllWords (LettersIn (active :: rest))
      (Certificate.bind first.cert replacement)
    apply Certificate.allWords_bind
      (P := LettersIn (active :: rest)) first.cert replacement
    intro term hterm
    have hnormal := first.normal term hterm
    simpa only [replacement, dif_pos hnormal] using
      (finish term.2 hnormal).supported
  · change Certificate.AllWords
      (fun output => output.count active ≤ input.count active)
      (Certificate.bind first.cert replacement)
    apply Certificate.allWords_bind
      (P := fun output => output.count active ≤ input.count active)
      first.cert replacement
    intro term hterm output houtput
    have hnormal := first.normal term hterm
    have hout : output ∈ (finish term.2 hnormal).cert := by
      simpa only [replacement, dif_pos hnormal] using houtput
    exact ((finish term.2 hnormal).count_le output hout).trans
      (first.count_le term hterm)

/-! ## Expanding a normal group word into nonempty difference words -/

/-- The exact expansion of `delta` of a product.  Its terms are precisely
the nonempty ordered subwords, with repetitions retained. -/
def deltaProductCert : List Letter → Certificate.Cert Letter
  | [] => []
  | l :: word =>
      [(1, [l])] ++ deltaProductCert word ++
        Certificate.product [(1, [l])] (deltaProductCert word)

theorem eval_deltaProductCert (letterValue : Letter → G) :
    ∀ word,
      Certificate.eval (fun l => delta G (letterValue l))
          (deltaProductCert word) =
        delta G ((word.map letterValue).prod) := by
  intro word
  induction word with
  | nil => simp [deltaProductCert]
  | cons l word ih =>
      simp only [deltaProductCert, Certificate.eval_append,
        Certificate.eval_product, Certificate.eval_cons,
        Certificate.eval_nil, Certificate.evalWord_cons,
        Certificate.evalWord_nil, mul_one, one_smul, ih,
        List.map_cons, List.prod_cons]
      rw [delta_mul]
      abel

theorem allWords_deltaProductCert {P : Letter → Prop} :
    ∀ {word : List Letter},
      (∀ l ∈ word, P l) →
      Certificate.AllWords
        (fun output => output ≠ [] ∧ ∀ l ∈ output, P l)
        (deltaProductCert word) := by
  intro word hword
  induction word with
  | nil => simp [deltaProductCert, Certificate.AllWords]
  | cons head tail ih =>
      have hhead : P head := hword head (by simp)
      have htail : ∀ l ∈ tail, P l := by
        intro l hl
        exact hword l (by simp [hl])
      have iht := ih htail
      intro term hterm
      simp only [deltaProductCert] at hterm
      rcases List.mem_append.mp hterm with hterm | hproduct
      rcases List.mem_append.mp hterm with hsingle | htailTerm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsingle
        subst term
        exact ⟨by simp, by simpa using hhead⟩
      · exact iht term htailTerm
      · simp only [Certificate.product, List.mem_flatMap,
          List.mem_map] at hproduct
        rcases hproduct with
          ⟨left, hleft, right, hright, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hleft
        subst left
        have hr := iht right hright
        constructor
        · simp
        · intro l hl
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hl
          rcases hl with rfl | hl
          · exact hhead
          · exact hr.2 l hl

theorem allWords_deltaProductCert_laterThan (active : Letter)
    {word : List Letter} (hword : LaterThan active word) :
    Certificate.AllWords (LaterThan active) (deltaProductCert word) := by
  have h := allWords_deltaProductCert
    (P := fun l => active < l) hword
  intro term hterm
  exact (h term hterm).2

theorem minWeight_deltaProductCert (letterWeight : Letter → ℕ)
    {n : ℕ} (hn : 1 ≤ n) {word : List Letter}
    (hword : ∀ l ∈ word, n ≤ letterWeight l) :
    Certificate.MinWeight letterWeight n (deltaProductCert word) := by
  have h := allWords_deltaProductCert
    (P := fun l => n ≤ letterWeight l) hword
  intro term hterm
  rcases term with ⟨coefficient, output⟩
  rcases h (coefficient, output) hterm with ⟨hne, hall⟩
  cases output with
  | nil => exact (hne rfl).elim
  | cons head tail =>
      change n ≤ letterWeight head + (tail.map letterWeight).sum
      exact (hall head (by simp)).trans (Nat.le_add_right _ _)

end Tahara
