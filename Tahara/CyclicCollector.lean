import Tahara.Collector
import Tahara.BasicProductBasis
import Tahara.PowerReduction

/-!
# The collector specialized to cyclic lower-central coordinates

This file supplies the concrete finite alphabet used in B2--B17.  Its four
constructor blocks are ordered by lower-central weight.
-/

namespace Tahara

universe u

variable {G : Type u} [Group G]

/-- The four blocks of the collection alphabet. -/
inductive BasicLetter (s t r q : ℕ)
  | x : Fin s → BasicLetter s t r q
  | y : Fin t → BasicLetter s t r q
  | z : Fin r → BasicLetter s t r q
  | central : Fin q → BasicLetter s t r q

namespace BasicLetter

def sumEquiv (s t r q : ℕ) :
    BasicLetter s t r q ≃ Fin s ⊕ (Fin t ⊕ (Fin r ⊕ Fin q)) where
  toFun
    | x i => Sum.inl i
    | y k => Sum.inr (Sum.inl k)
    | z l => Sum.inr (Sum.inr (Sum.inl l))
    | central m => Sum.inr (Sum.inr (Sum.inr m))
  invFun
    | Sum.inl i => x i
    | Sum.inr (Sum.inl k) => y k
    | Sum.inr (Sum.inr (Sum.inl l)) => z l
    | Sum.inr (Sum.inr (Sum.inr m)) => central m
  left_inv l := by cases l <;> rfl
  right_inv l := by
    cases l with
    | inl i => rfl
    | inr tail₁ =>
        cases tail₁ with
        | inl k => rfl
        | inr tail₂ =>
            cases tail₂ <;> rfl

def fourFinEquiv (s t r q : ℕ) :
    (Fin s ⊕ (Fin t ⊕ (Fin r ⊕ Fin q))) ≃ Fin (s + (t + (r + q))) :=
  (Equiv.sumCongr (Equiv.refl (Fin s))
      ((Equiv.sumCongr (Equiv.refl (Fin t)) finSumFinEquiv).trans
        finSumFinEquiv)).trans
    finSumFinEquiv

def finEquiv (s t r q : ℕ) :
    BasicLetter s t r q ≃ Fin (s + (t + (r + q))) :=
  (sumEquiv s t r q).trans (fourFinEquiv s t r q)

instance (s t r q : ℕ) : Fintype (BasicLetter s t r q) :=
  Fintype.ofEquiv (Fin (s + (t + (r + q)))) (finEquiv s t r q).symm

instance (s t r q : ℕ) : LinearOrder (BasicLetter s t r q) :=
  LinearOrder.lift' (finEquiv s t r q) (finEquiv s t r q).injective

@[simp] theorem finEquiv_x {s t r q : ℕ} (i : Fin s) :
    (finEquiv s t r q) (x i) =
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right s (t + (r + q)))⟩ := by
  rfl

@[simp] theorem finEquiv_y {s t r q : ℕ} (k : Fin t) :
    ((finEquiv s t r q) (y k)).val = s + k.val := by
  rfl

@[simp] theorem finEquiv_z {s t r q : ℕ} (l : Fin r) :
    ((finEquiv s t r q) (z l)).val = s + (t + l.val) := by
  rfl

@[simp] theorem finEquiv_central {s t r q : ℕ} (m : Fin q) :
    ((finEquiv s t r q) (central m)).val = s + (t + (r + m.val)) := by
  rfl

end BasicLetter

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

abbrev CollectionLetter := BasicLetter C.s C.t C.r D.q

noncomputable def collectionLetterValue : CollectionLetter C D → G
  | .x i => C.x i
  | .y k => C.y k
  | .z l => C.z l
  | .central m => D.generator m

def collectionLetterWeight : CollectionLetter C D → ℕ
  | .x _ => 1
  | .y _ => 2
  | .z _ => 3
  | .central _ => 4

@[simp] theorem collectionLetterWeight_pos (l : CollectionLetter C D) :
    1 ≤ collectionLetterWeight C D l := by
  cases l <;> simp [collectionLetterWeight]

theorem collectionLetter_lt_of_weight_lt {a b : CollectionLetter C D}
    (h : collectionLetterWeight C D a < collectionLetterWeight C D b) :
    a < b := by
  change (BasicLetter.finEquiv C.s C.t C.r D.q a).val <
    (BasicLetter.finEquiv C.s C.t C.r D.q b).val
  cases a <;> cases b <;>
    simp_all [collectionLetterWeight] <;> omega

theorem prod_orderedPowerWord {I M : Type*} [Fintype I] [LinearOrder I]
    [Monoid M] (g : I → M) (a : I → ℕ) :
    (orderedPowerWord g a).prod = orderedProduct fun i => g i ^ a i := by
  unfold orderedPowerWord orderedProduct
  generalize (Finset.univ : Finset I).sort (fun x y => x ≤ y) = indices
  induction indices with
  | nil => simp
  | cons i indices ih =>
      simp only [List.flatMap_cons, List.prod_append, List.prod_replicate,
        List.map_cons, List.prod_cons]
      rw [ih]

/-- The literal alphabet word attached to a bounded exponent tuple. -/
noncomputable def collectionWord (a : BasicExponent C D) :
    List (CollectionLetter C D) :=
  orderedPowerWord BasicLetter.x (fun i => (a.xExp i).val) ++
  orderedPowerWord BasicLetter.y (fun k => (a.yExp k).val) ++
  orderedPowerWord BasicLetter.z (fun l => (a.zExp l).val) ++
  orderedPowerWord BasicLetter.central (fun m => (a.centralExp m).val)

def basicExponentMultiplicity (a : BasicExponent C D) :
    CollectionLetter C D → ℕ
  | .x i => (a.xExp i).val
  | .y k => (a.yExp k).val
  | .z l => (a.zExp l).val
  | .central m => (a.centralExp m).val

theorem collectionWord_count (a : BasicExponent C D)
    (l : CollectionLetter C D) :
    (collectionWord C D a).count l = basicExponentMultiplicity C D a l := by
  classical
  cases l <;> simp [collectionWord, basicExponentMultiplicity, count_orderedPowerWord_eq_sum]

theorem collectionWord_ordered (a : BasicExponent C D) :
    OrderedWord (collectionWord C D a) := by
  unfold OrderedWord collectionWord
  simp only [List.pairwise_append, List.mem_append, or_imp, forall_and]
  repeat' apply And.intro
  all_goals first
    | apply orderedPowerWord_pairwise; intro i j hij
    | apply orderedPowerWord_before; intro i j
  all_goals
    change (BasicLetter.finEquiv C.s C.t C.r D.q _).val ≤
      (BasicLetter.finEquiv C.s C.t C.r D.q _).val
    simp only [BasicLetter.finEquiv_x, BasicLetter.finEquiv_y,
      BasicLetter.finEquiv_z, BasicLetter.finEquiv_central]
    omega

theorem weight_collectionWord (a : BasicExponent C D) :
    Certificate.weight (collectionLetterWeight C D) (collectionWord C D a) =
      basicWeight C D a := by
  simp only [collectionWord, Certificate.weight, List.map_append, List.sum_append]
  rw [sum_map_orderedPowerWord, sum_map_orderedPowerWord,
    sum_map_orderedPowerWord, sum_map_orderedPowerWord]
  simp only [collectionLetterWeight, mul_one]
  simp [basicWeight, Finset.mul_sum, mul_comm, ]

theorem map_collectionWord (a : BasicExponent C D) :
    (collectionWord C D a).map (collectionLetterValue C D) =
      basicDeltaWord C D a := by
  simp [collectionWord, basicDeltaWord, orderedPowerWord,
    collectionLetterValue, List.map_flatMap]

theorem prod_collectionWord (a : BasicExponent C D) :
    ((collectionWord C D a).map (collectionLetterValue C D)).prod =
      basicGroupWord C D a := by
  rw [map_collectionWord]
  simp only [basicDeltaWord, List.prod_append]
  rw [prod_orderedPowerWord, prod_orderedPowerWord,
    prod_orderedPowerWord, prod_orderedPowerWord]
  rfl

theorem evalWord_collectionWord (a : BasicExponent C D) :
    Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l))
        (collectionWord C D a) = basicProduct C D a := by
  unfold Certificate.evalWord basicProduct deltaWord
  rw [← map_collectionWord C D a, List.map_map]
  rfl

/-! ## Vanishing of coordinates below a lower-central layer -/

def xZero : XExponent C := fun i =>
  ⟨0, lt_of_lt_of_le Nat.zero_lt_two (C.d_ge_two i)⟩

def yZero : YExponent C := fun k =>
  ⟨0, lt_of_lt_of_le Nat.zero_lt_two (C.e_ge_two k)⟩

def zZero : ZExponent C := fun l =>
  ⟨0, lt_of_lt_of_le Nat.zero_lt_two (C.f_ge_two l)⟩

@[simp] theorem xWord_zero :
    xWord C (xZero C) = 1 := by
  simp [xWord, xZero, orderedProduct]

@[simp] theorem yWord_zero :
    yWord C (yZero C) = 1 := by
  simp [yWord, yZero, orderedProduct]

@[simp] theorem zWord_zero :
    zWord C (zZero C) = 1 := by
  simp [zWord, zZero, orderedProduct]

theorem xExponent_basicGroupWord (a : BasicExponent C D) :
    xExponent C (basicGroupWord C D a) = a.xExp := by
  rw [basicGroupWord_eq_forwardEval]
  exact xExponent_forwardNormalEval C ((fullyBoundedToNormal C D) a)

theorem yExponent_basicGroupWord (a : BasicExponent C D) :
    yExponent C (xForwardRemainder C (basicGroupWord C D a)) = a.yExp := by
  rw [basicGroupWord_eq_forwardEval]
  exact yExponent_xForwardRemainder_forwardNormalEval C
    ((fullyBoundedToNormal C D) a)

theorem zExponent_basicGroupWord (a : BasicExponent C D) :
    zExponent C (yForwardRemainder C
        (xForwardRemainder C (basicGroupWord C D a))) = a.zExp := by
  rw [basicGroupWord_eq_forwardEval]
  exact zExponent_yForwardRemainder_xForwardRemainder_forwardNormalEval C
    ((fullyBoundedToNormal C D) a)

noncomputable def collectionExponent (g : G) : BasicExponent C D :=
  (basicGroupWordEquiv C D).symm g

@[simp] theorem basicGroupWord_collectionExponent (g : G) :
    basicGroupWord C D (collectionExponent C D g) = g :=
  (basicGroupWordEquiv C D).apply_symm_apply g

theorem collectionExponent_x_eq_zero {g : G} (hg : g ∈ gamma G 2) :
    (collectionExponent C D g).xExp = xZero C := by
  have hxzero : xExponent C g = xZero C := by
    apply xExponent_unique C g
    simpa only [EqMod, xWord_zero, inv_one, mul_one] using hg
  have hx := xExponent_basicGroupWord C D (collectionExponent C D g)
  rw [basicGroupWord_collectionExponent] at hx
  exact hx.symm.trans hxzero

theorem xForwardRemainder_eq_of_mem_gamma2 {g : G} (hg : g ∈ gamma G 2)
    (hx : xExponent C g = xZero C) :
    xForwardRemainder C g = ⟨g, hg⟩ := by
  apply Subtype.ext
  change (xWord C (xExponent C g))⁻¹ * g = g
  rw [hx, xWord_zero]
  simp

theorem collectionExponent_y_eq_zero {g : G} (hg : g ∈ gamma G 3) :
    (collectionExponent C D g).yExp = yZero C := by
  have hg2 : g ∈ gamma G 2 :=
    gamma_antitone (G := G) (by omega : 2 ≤ 3) hg
  have hxzero : xExponent C g = xZero C := by
    apply xExponent_unique C g
    simpa only [EqMod, xWord_zero, inv_one, mul_one] using hg2
  let g2 : gamma G 2 := ⟨g, hg2⟩
  have hyzero : yExponent C g2 = yZero C := by
    apply yExponent_unique C g2
    simpa only [EqMod, yWord_zero, inv_one, mul_one] using hg
  have hy := yExponent_basicGroupWord C D (collectionExponent C D g)
  rw [basicGroupWord_collectionExponent,
    xForwardRemainder_eq_of_mem_gamma2 C hg2 hxzero] at hy
  exact hy.symm.trans hyzero

theorem yForwardRemainder_eq_of_mem_gamma3 {g : G} (hg : g ∈ gamma G 3)
    (hg2 : g ∈ gamma G 2)
    (hy : yExponent C (⟨g, hg2⟩ : gamma G 2) = yZero C) :
    yForwardRemainder C (⟨g, hg2⟩ : gamma G 2) = ⟨g, hg⟩ := by
  apply Subtype.ext
  change (yWord C (yExponent C (⟨g, hg2⟩ : gamma G 2)))⁻¹ * g = g
  rw [hy, yWord_zero]
  simp

theorem collectionExponent_z_eq_zero {g : G} (hg : g ∈ gamma G 4) :
    (collectionExponent C D g).zExp = zZero C := by
  have hg2 : g ∈ gamma G 2 :=
    gamma_antitone (G := G) (by omega : 2 ≤ 4) hg
  have hg3 : g ∈ gamma G 3 :=
    gamma_antitone (G := G) (by omega : 3 ≤ 4) hg
  have hxzero : xExponent C g = xZero C := by
    apply xExponent_unique C g
    simpa only [EqMod, xWord_zero, inv_one, mul_one] using hg2
  let g2 : gamma G 2 := ⟨g, hg2⟩
  have hyzero : yExponent C g2 = yZero C := by
    apply yExponent_unique C g2
    simpa only [EqMod, yWord_zero, inv_one, mul_one] using hg3
  let g3 : gamma G 3 := ⟨g, hg3⟩
  have hzzero : zExponent C g3 = zZero C := by
    apply zExponent_unique C g3
    simpa only [EqMod, zWord_zero, inv_one, mul_one] using hg
  have hz := zExponent_basicGroupWord C D (collectionExponent C D g)
  rw [basicGroupWord_collectionExponent,
    xForwardRemainder_eq_of_mem_gamma2 C hg2 hxzero,
    yForwardRemainder_eq_of_mem_gamma3 C hg3 hg2 hyzero] at hz
  exact hz.symm.trans hzzero

/-! ## Higher-layer normal words -/

noncomputable def normalCollectionWord (g : G) :
    List (CollectionLetter C D) :=
  collectionWord C D (collectionExponent C D g)

theorem prod_normalCollectionWord (g : G) :
    ((normalCollectionWord C D g).map (collectionLetterValue C D)).prod = g := by
  rw [normalCollectionWord, prod_collectionWord,
    basicGroupWord_collectionExponent]

@[simp] theorem orderedPowerWord_xZero :
    orderedPowerWord (BasicLetter.x : Fin C.s → CollectionLetter C D)
      (fun i => (xZero C i).val) = [] := by
  simpa [xZero] using
    (orderedPowerWord_zero
      (BasicLetter.x : Fin C.s → CollectionLetter C D))

@[simp] theorem orderedPowerWord_yZero :
    orderedPowerWord (BasicLetter.y : Fin C.t → CollectionLetter C D)
      (fun k => (yZero C k).val) = [] := by
  simpa [yZero] using
    (orderedPowerWord_zero
      (BasicLetter.y : Fin C.t → CollectionLetter C D))

@[simp] theorem orderedPowerWord_zZero :
    orderedPowerWord (BasicLetter.z : Fin C.r → CollectionLetter C D)
      (fun l => (zZero C l).val) = [] := by
  simpa [zZero] using
    (orderedPowerWord_zero
      (BasicLetter.z : Fin C.r → CollectionLetter C D))

theorem collectionWord_weight_ge_two (a : BasicExponent C D)
    (hx : a.xExp = xZero C) :
    ∀ l ∈ collectionWord C D a, 2 ≤ collectionLetterWeight C D l := by
  intro l hl
  simp only [collectionWord, hx, orderedPowerWord_xZero, List.nil_append,
    List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · rcases List.mem_flatMap.mp hl with ⟨k, _hk, hrep⟩
    have : l = BasicLetter.y k := List.eq_of_mem_replicate hrep
    subst l
    simp [collectionLetterWeight]
  · rcases List.mem_flatMap.mp hl with ⟨k, _hk, hrep⟩
    have : l = BasicLetter.z k := List.eq_of_mem_replicate hrep
    subst l
    simp [collectionLetterWeight]
  · rcases List.mem_flatMap.mp hl with ⟨k, _hk, hrep⟩
    have : l = BasicLetter.central k := List.eq_of_mem_replicate hrep
    subst l
    simp [collectionLetterWeight]

theorem collectionWord_weight_ge_three (a : BasicExponent C D)
    (hx : a.xExp = xZero C) (hy : a.yExp = yZero C) :
    ∀ l ∈ collectionWord C D a, 3 ≤ collectionLetterWeight C D l := by
  intro l hl
  simp only [collectionWord, hx, hy, orderedPowerWord_xZero,
    orderedPowerWord_yZero,
    List.nil_append, List.mem_append] at hl
  rcases hl with hl | hl
  · rcases List.mem_flatMap.mp hl with ⟨k, _hk, hrep⟩
    have : l = BasicLetter.z k := List.eq_of_mem_replicate hrep
    subst l
    simp [collectionLetterWeight]
  · rcases List.mem_flatMap.mp hl with ⟨k, _hk, hrep⟩
    have : l = BasicLetter.central k :=
      List.eq_of_mem_replicate hrep
    subst l
    simp [collectionLetterWeight]

theorem collectionWord_weight_ge_four (a : BasicExponent C D)
    (hx : a.xExp = xZero C) (hy : a.yExp = yZero C)
    (hz : a.zExp = zZero C) :
    ∀ l ∈ collectionWord C D a, 4 ≤ collectionLetterWeight C D l := by
  intro l hl
  simp only [collectionWord, hx, hy, hz, orderedPowerWord_xZero,
    orderedPowerWord_yZero, orderedPowerWord_zZero,
    List.nil_append] at hl
  rcases List.mem_flatMap.mp hl with ⟨k, _hk, hrep⟩
  have : l = BasicLetter.central k :=
    List.eq_of_mem_replicate hrep
  subst l
  simp [collectionLetterWeight]

theorem normalCollectionWord_weight_ge {n : ℕ} (hn2 : 2 ≤ n)
    (hn4 : n ≤ 4) {g : G} (hg : g ∈ gamma G n) :
    ∀ l ∈ normalCollectionWord C D g,
      n ≤ collectionLetterWeight C D l := by
  interval_cases n
  · exact collectionWord_weight_ge_two C D (collectionExponent C D g)
      (collectionExponent_x_eq_zero C D hg)
  · have hg2 : g ∈ gamma G 2 :=
      gamma_antitone (G := G) (by omega : 2 ≤ 3) hg
    exact collectionWord_weight_ge_three C D (collectionExponent C D g)
      (collectionExponent_x_eq_zero C D hg2)
      (collectionExponent_y_eq_zero C D hg)
  · have hg2 : g ∈ gamma G 2 :=
      gamma_antitone (G := G) (by omega : 2 ≤ 4) hg
    have hg3 : g ∈ gamma G 3 :=
      gamma_antitone (G := G) (by omega : 3 ≤ 4) hg
    exact collectionWord_weight_ge_four C D (collectionExponent C D g)
      (collectionExponent_x_eq_zero C D hg2)
      (collectionExponent_y_eq_zero C D hg3)
      (collectionExponent_z_eq_zero C D hg)

theorem collectionLetterValue_mem_gamma (l : CollectionLetter C D) :
    collectionLetterValue C D l ∈ gamma G (collectionLetterWeight C D l) := by
  cases l with
  | x i => simp [collectionLetterValue, collectionLetterWeight, gamma_one]
  | y k => exact C.y_mem k
  | z l => exact C.z_mem l
  | central m => exact (D.generator m).2

theorem collection_commR_mem_gamma (later active : CollectionLetter C D) :
    commR (collectionLetterValue C D later)
        (collectionLetterValue C D active) ∈
      gamma G (collectionLetterWeight C D later +
        collectionLetterWeight C D active) := by
  apply gamma_commutator_le
      (collectionLetterWeight C D later)
      (collectionLetterWeight C D active)
      (collectionLetterWeight_pos C D later)
      (collectionLetterWeight_pos C D active)
  exact commR_mem_commutator
    (collectionLetterValue_mem_gamma C D later)
    (collectionLetterValue_mem_gamma C D active)

/-! ## Concrete local corrections and the specialized collector -/

/-- B2: expand the bounded normal word of a commutator when its weight is at
most four.  In weight at least five the correction is empty. -/
noncomputable def collectionCorrection
    (active later : CollectionLetter C D) :
    Certificate.Cert (CollectionLetter C D) :=
  let n := collectionLetterWeight C D later +
    collectionLetterWeight C D active
  let g := commR (collectionLetterValue C D later)
    (collectionLetterValue C D active)
  if n ≤ 4 then deltaProductCert (normalCollectionWord C D g) else []

theorem eval_collectionCorrection (hclass : gamma G 5 = ⊥)
    (active later : CollectionLetter C D) :
    Certificate.eval
        (fun l => delta G (collectionLetterValue C D l))
        (collectionCorrection C D active later) =
      delta G (commR (collectionLetterValue C D later)
        (collectionLetterValue C D active)) := by
  let n := collectionLetterWeight C D later +
    collectionLetterWeight C D active
  let g := commR (collectionLetterValue C D later)
    (collectionLetterValue C D active)
  change Certificate.eval
      (fun l => delta G (collectionLetterValue C D l))
      (if n ≤ 4 then deltaProductCert (normalCollectionWord C D g) else []) =
    delta G g
  split_ifs with hn
  · rw [eval_deltaProductCert, prod_normalCollectionWord]
  · have hg : g ∈ gamma G n := collection_commR_mem_gamma C D later active
    have hn5 : 5 ≤ n := by omega
    have hg5 : g ∈ gamma G 5 :=
      gamma_antitone (G := G) hn5 hg
    rw [hclass] at hg5
    have gone : g = 1 := Subgroup.mem_bot.mp hg5
    simp [gone]

theorem collectionCorrection_later (hclass : gamma G 5 = ⊥)
    (active later : CollectionLetter C D) :
    Certificate.AllWords (LaterThan active)
      (collectionCorrection C D active later) := by
  let n := collectionLetterWeight C D later +
    collectionLetterWeight C D active
  let g := commR (collectionLetterValue C D later)
    (collectionLetterValue C D active)
  change Certificate.AllWords (LaterThan active)
    (if n ≤ 4 then deltaProductCert (normalCollectionWord C D g) else [])
  split_ifs with hn
  · apply allWords_deltaProductCert_laterThan
    have hn2 : 2 ≤ n := by
      dsimp only [n]
      have hlater := collectionLetterWeight_pos C D later
      have hactive := collectionLetterWeight_pos C D active
      omega
    have hg : g ∈ gamma G n := collection_commR_mem_gamma C D later active
    have hnormal := normalCollectionWord_weight_ge C D hn2 hn hg
    intro l hl
    apply collectionLetter_lt_of_weight_lt C D
    have hlw := hnormal l hl
    have hlaterPos := collectionLetterWeight_pos C D later
    dsimp only [n] at hlw
    omega
  · simp [Certificate.AllWords]

theorem collectionCorrection_weight (hclass : gamma G 5 = ⊥)
    (active later : CollectionLetter C D) :
    Certificate.MinWeight (collectionLetterWeight C D)
      (collectionLetterWeight C D later + collectionLetterWeight C D active)
      (collectionCorrection C D active later) := by
  let n := collectionLetterWeight C D later +
    collectionLetterWeight C D active
  let g := commR (collectionLetterValue C D later)
    (collectionLetterValue C D active)
  change Certificate.MinWeight (collectionLetterWeight C D) n
    (if n ≤ 4 then deltaProductCert (normalCollectionWord C D g) else [])
  split_ifs with hn
  · apply minWeight_deltaProductCert
    · dsimp only [n]
      have hlater := collectionLetterWeight_pos C D later
      omega
    · have hn2 : 2 ≤ n := by
        dsimp only [n]
        have hlater := collectionLetterWeight_pos C D later
        have hactive := collectionLetterWeight_pos C D active
        omega
      have hg : g ∈ gamma G n := collection_commR_mem_gamma C D later active
      exact normalCollectionWord_weight_ge C D hn2 hn hg
  · simp [Certificate.MinWeight, Certificate.AllWords]

/-- B16 specialized to the actual cyclic-coordinate alphabet. -/
theorem exists_cyclicOrderedCollection (hclass : gamma G 5 = ⊥)
    (input : List (CollectionLetter C D)) :
    Nonempty (OrderedCollection
      (Finset.univ.sort (fun a b : CollectionLetter C D => a ≤ b))
      (collectionLetterValue C D) (collectionLetterWeight C D) input) := by
  apply exists_orderedCollection
    (collectionLetterValue C D) (collectionLetterWeight C D)
    (fun active later _ => collectionCorrection C D active later)
  · intro active later h
    exact eval_collectionCorrection C D hclass active later
  · intro active later h
    exact collectionCorrection_later C D hclass active later
  · intro active later h
    exact collectionCorrection_weight C D hclass active later

def lettersAfter (active : CollectionLetter C D) :
    List (CollectionLetter C D) :=
  (Finset.univ.filter fun l => active < l).sort (fun a b => a ≤ b)

theorem active_cons_lettersAfter_sorted (active : CollectionLetter C D) :
    (active :: lettersAfter C D active).Pairwise (fun a b => a ≤ b) := by
  rw [List.pairwise_cons]
  constructor
  · intro b hb
    have hb' : active < b := by
      simpa [lettersAfter, Finset.mem_sort] using hb
    exact hb'.le
  · exact Finset.sort_sorted (fun a b : CollectionLetter C D => a ≤ b)
      (Finset.univ.filter fun l => active < l)

theorem active_cons_lettersAfter_nodup (active : CollectionLetter C D) :
    (active :: lettersAfter C D active).Nodup := by
  rw [List.nodup_cons]
  constructor
  · simp [lettersAfter, Finset.mem_sort]
  · exact Finset.sort_nodup (fun a b : CollectionLetter C D => a ≤ b)
      (Finset.univ.filter fun l => active < l)

theorem active_cons_lettersAfter_upwardClosed
    (active : CollectionLetter C D) :
    UpwardClosed (active :: lettersAfter C D active) := by
  intro a ha b hab
  rcases List.mem_cons.mp ha with rfl | ha
  · by_cases hba : b = a
    · simp [hba]
    · apply List.mem_cons_of_mem
      simp only [lettersAfter, Finset.mem_sort, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact lt_of_le_of_ne hab (Ne.symm hba)
  · apply List.mem_cons_of_mem
    simp only [lettersAfter, Finset.mem_sort, Finset.mem_filter,
      Finset.mem_univ, true_and] at ha ⊢
    exact ha.trans_le hab

/-- B15--B16 on the suffix beginning with `active`, with the active-count
bound needed by C5--C7. -/
theorem exists_cyclicInitialOrderedCollection (hclass : gamma G 5 = ⊥)
    (active : CollectionLetter C D) (input : List (CollectionLetter C D))
    (hinput : AtLeast active input) :
    Nonempty (InitialOrderedCollection
      (active :: lettersAfter C D active)
      (collectionLetterValue C D) (collectionLetterWeight C D)
      active input) := by
  apply exists_initialOrderedCollection_of_list
    (collectionLetterValue C D) (collectionLetterWeight C D)
    (fun active later _ => collectionCorrection C D active later)
    (fun active later _ => eval_collectionCorrection C D hclass active later)
    (fun active later _ => collectionCorrection_later C D hclass active later)
    (fun active later _ => collectionCorrection_weight C D hclass active later)
    active (lettersAfter C D active)
    (active_cons_lettersAfter_sorted C D active)
    (active_cons_lettersAfter_nodup C D active)
    (active_cons_lettersAfter_upwardClosed C D active)
    input
  intro l hl
  have hal := hinput l hl
  by_cases hla : l = active
  · simp [hla]
  · apply List.mem_cons_of_mem
    simp only [lettersAfter, Finset.mem_sort, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact lt_of_le_of_ne hal (Ne.symm hla)

/-! ## B17: ordered spanning of augmentation powers -/

noncomputable def normalDifferenceCert (g : G) :
    Certificate.Cert (CollectionLetter C D) :=
  deltaProductCert (normalCollectionWord C D g)

theorem eval_normalDifferenceCert (g : G) :
    Certificate.eval
        (fun l => delta G (collectionLetterValue C D l))
        (normalDifferenceCert C D g) = delta G g := by
  rw [normalDifferenceCert, eval_deltaProductCert,
    prod_normalCollectionWord]

theorem minWeight_normalDifferenceCert (g : G) :
    Certificate.MinWeight (collectionLetterWeight C D) 1
      (normalDifferenceCert C D g) := by
  rw [normalDifferenceCert]
  apply minWeight_deltaProductCert
    (letterWeight := collectionLetterWeight C D)
    (word := normalCollectionWord C D g) (n := 1) (by omega)
  intro l hl
  exact collectionLetterWeight_pos C D l

/-- Before collection, expand a product of arbitrary group differences into
words in the cyclic-coordinate alphabet. -/
noncomputable def groupWordCert : List G →
    Certificate.Cert (CollectionLetter C D)
  | [] => [(1, [])]
  | g :: word => Certificate.product (normalDifferenceCert C D g)
      (groupWordCert word)

theorem eval_groupWordCert : ∀ word : List G,
    Certificate.eval
        (fun l => delta G (collectionLetterValue C D l))
        (groupWordCert C D word) = deltaWord G word := by
  intro word
  induction word with
  | nil => simp [groupWordCert, deltaWord]
  | cons g word ih =>
      simp only [groupWordCert, Certificate.eval_product,
        eval_normalDifferenceCert, ih, deltaWord_cons]

theorem minWeight_groupWordCert : ∀ word : List G,
    Certificate.MinWeight (collectionLetterWeight C D) word.length
      (groupWordCert C D word) := by
  intro word
  induction word with
  | nil =>
      intro term hterm
      simp only [groupWordCert, List.mem_cons, List.not_mem_nil,
        or_false] at hterm
      subst term
      exact Nat.zero_le _
  | cons g word ih =>
      simpa only [List.length_cons, Nat.add_comm] using
        Certificate.minWeight_product (collectionLetterWeight C D)
          (minWeight_normalDifferenceCert C D g) ih

/-- Collect every term of an existing certificate. -/
theorem exists_collectedCertificate (hclass : gamma G 5 = ⊥)
    {n : ℕ} (source : Certificate.Cert (CollectionLetter C D))
    (hsource : Certificate.MinWeight (collectionLetterWeight C D) n source) :
    ∃ output : Certificate.Cert (CollectionLetter C D),
      Certificate.eval
          (fun l => delta G (collectionLetterValue C D l)) output =
        Certificate.eval
          (fun l => delta G (collectionLetterValue C D l)) source ∧
      Certificate.AllWords OrderedWord output ∧
      Certificate.MinWeight (collectionLetterWeight C D) n output := by
  classical
  let collected : ∀ word : List (CollectionLetter C D),
      OrderedCollection
        (Finset.univ.sort (fun a b : CollectionLetter C D => a ≤ b))
        (collectionLetterValue C D) (collectionLetterWeight C D) word :=
    fun word => Classical.choice (exists_cyclicOrderedCollection C D hclass word)
  let replacement : List (CollectionLetter C D) →
      Certificate.Cert (CollectionLetter C D) :=
    fun word => (collected word).cert
  refine ⟨Certificate.bind source replacement, ?_, ?_, ?_⟩
  · apply Certificate.eval_bind
    intro term hterm
    exact (collected term.2).eval_eq
  · apply Certificate.allWords_bind (P := OrderedWord) source replacement
    intro term hterm
    exact (collected term.2).ordered
  · apply Certificate.minWeight_bind
      (collectionLetterWeight C D) source replacement hsource
    intro term hterm
    exact (collected term.2).minWeight

theorem exists_orderedGroupWordCertificate (hclass : gamma G 5 = ⊥)
    (word : List G) :
    ∃ output : Certificate.Cert (CollectionLetter C D),
      Certificate.eval
          (fun l => delta G (collectionLetterValue C D l)) output =
        deltaWord G word ∧
      Certificate.AllWords OrderedWord output ∧
      Certificate.MinWeight (collectionLetterWeight C D) word.length output := by
  obtain ⟨output, heval, hordered, hweight⟩ :=
    exists_collectedCertificate C D hclass (groupWordCert C D word)
      (minWeight_groupWordCert C D word)
  exact ⟨output, heval.trans (eval_groupWordCert C D word),
    hordered, hweight⟩

/-- The submodule generated by ordered alphabet words of assigned weight at
least `n`. -/
noncomputable def orderedWeightedSpan (n : ℕ) : Submodule ℤ (ZG G) :=
  Submodule.span ℤ {x | ∃ word : List (CollectionLetter C D),
    OrderedWord word ∧
    n ≤ Certificate.weight (collectionLetterWeight C D) word ∧
    Certificate.evalWord
      (fun l => delta G (collectionLetterValue C D l)) word = x}

theorem evalWord_mem_AugPow_weight :
    ∀ word : List (CollectionLetter C D),
      Certificate.evalWord
          (fun l => delta G (collectionLetterValue C D l)) word ∈
        AugPow G (Certificate.weight (collectionLetterWeight C D) word) := by
  intro word
  induction word with
  | nil => simp [Certificate.evalWord, Certificate.weight, AugPow]
  | cons l word ih =>
      change delta G (collectionLetterValue C D l) *
          Certificate.evalWord
            (fun l => delta G (collectionLetterValue C D l)) word ∈
        AugPow G (collectionLetterWeight C D l +
          Certificate.weight (collectionLetterWeight C D) word)
      exact mul_mem_AugPow_all G
        (delta_gamma_mem (collectionLetterWeight C D l)
          (collectionLetterValue_mem_gamma C D l)) ih

theorem eval_mem_orderedWeightedSpan {n : ℕ}
    {cert : Certificate.Cert (CollectionLetter C D)}
    (hordered : Certificate.AllWords OrderedWord cert)
    (hweight : Certificate.MinWeight (collectionLetterWeight C D) n cert) :
    Certificate.eval
        (fun l => delta G (collectionLetterValue C D l)) cert ∈
      orderedWeightedSpan C D n := by
  induction cert with
  | nil => simp [Certificate.eval]
  | cons term cert ih =>
      rw [Certificate.eval_cons]
      apply Submodule.add_mem
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨term.2, hordered term (by simp), hweight term (by simp), rfl⟩
      · apply ih
        · intro source hsource
          exact hordered source (by simp [hsource])
        · intro source hsource
          exact hweight source (by simp [hsource])

theorem orderedWeightedSpan_le_AugPow {n : ℕ} (hn : 1 ≤ n) :
    orderedWeightedSpan C D n ≤ AugPow G n := by
  apply Submodule.span_le.mpr
  intro x hx
  rcases hx with ⟨word, _hordered, hweight, rfl⟩
  exact AugPow_antitone_of_pos G hn hweight
    (evalWord_mem_AugPow_weight C D word)

/-- B17: ordered products of assigned weight at least `n` span exactly
`I^n`, for positive `n`. -/
theorem orderedWeightedSpan_eq_AugPow (hclass : gamma G 5 = ⊥)
    {n : ℕ} (hn : 1 ≤ n) :
    orderedWeightedSpan C D n = AugPow G n := by
  apply le_antisymm (orderedWeightedSpan_le_AugPow C D hn)
  rw [AugPow_eq_positive G (by omega)]
  apply Submodule.span_le.mpr
  intro x hx
  rcases hx with ⟨word, hlength, rfl⟩
  obtain ⟨cert, heval, hordered, hweight⟩ :=
    exists_orderedGroupWordCertificate C D hclass word
  rw [hlength] at hweight
  rw [← heval]
  exact eval_mem_orderedWeightedSpan C D hordered hweight

/-! ## Canonical exponent vectors for ordered words -/

/-- The (unbounded) multiplicity vector of a word. -/
def wordExponent (word : List (CollectionLetter C D)) :
    CollectionLetter C D → ℕ := fun l => word.count l

theorem wordExponent_collectionWord (a : BasicExponent C D) :
    wordExponent C D (collectionWord C D a) =
      basicExponentMultiplicity C D a := by
  funext l
  exact collectionWord_count C D a l

/-- The canonical ordered word of an unbounded exponent vector. -/
def exponentWord (a : CollectionLetter C D → ℕ) :
    List (CollectionLetter C D) :=
  orderedPowerWord (fun l => l) a

theorem exponentWord_perm (word : List (CollectionLetter C D)) :
    (exponentWord C D (wordExponent C D word)).Perm word := by
  apply List.perm_iff_count.mpr
  intro l
  unfold exponentWord wordExponent orderedPowerWord
  rw [List.count_flatMap]
  change (List.map
      (fun i => List.count l (List.replicate (List.count i word) i))
      (Finset.univ.sort
        (fun x y : CollectionLetter C D => x ≤ y))).sum =
    List.count l word
  have hp := ((Finset.sort_perm_toList (fun x y : CollectionLetter C D => x ≤ y)
    (Finset.univ : Finset (CollectionLetter C D))).map
      (fun i => List.count l (List.replicate (List.count i word) i)))
  rw [hp.sum_eq]
  classical
  let f : CollectionLetter C D → ℕ := fun i =>
    List.count l (List.replicate (List.count i word) i)
  change (List.map f
      (Finset.univ : Finset (CollectionLetter C D)).toList).sum =
    List.count l word
  rw [← List.sum_toFinset f (Finset.nodup_toList Finset.univ)]
  simp only [Finset.toList_toFinset]
  rw [Finset.sum_eq_single l]
  · simp [f]
  · intro b _ hbl
    dsimp only [f]
    rw [List.count_eq_zero]
    intro hmem
    exact hbl (List.eq_of_mem_replicate hmem).symm
  · simp

theorem exponentWord_ordered (a : CollectionLetter C D → ℕ) :
    OrderedWord (exponentWord C D a) := by
  unfold exponentWord orderedPowerWord OrderedWord
  generalize hindices : Finset.univ.sort
    (fun x y : CollectionLetter C D => x ≤ y) = indices
  have hsorted : indices.Pairwise (fun x y => x ≤ y) := by
    rw [← hindices]
    exact Finset.sort_sorted
      (fun x y : CollectionLetter C D => x ≤ y) Finset.univ
  change (indices.flatMap fun l => List.replicate (a l) l).Pairwise
    (fun x y => x ≤ y)
  clear hindices
  induction indices with
  | nil => simp
  | cons head tail ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      have hs : (∀ x ∈ tail, head ≤ x) ∧
          tail.Pairwise (fun x y => x ≤ y) := by
        apply List.pairwise_cons.mp
        simpa using hsorted
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hs.2, ?_⟩
      intro x hx y hy
      have hxhead : x = head := List.eq_of_mem_replicate hx
      subst x
      rcases List.mem_flatMap.mp hy with ⟨index, hindex, hrep⟩
      have hyindex : y = index := List.eq_of_mem_replicate hrep
      subst y
      exact hs.1 index hindex

theorem eq_exponentWord_of_ordered {word : List (CollectionLetter C D)}
    (hword : OrderedWord word) :
    word = exponentWord C D (wordExponent C D word) := by
  exact List.eq_of_perm_of_sorted (exponentWord_perm C D word).symm hword
    (exponentWord_ordered C D _)

/-! ## Full powers in the concrete alphabet -/

def collectionLetterModulus : CollectionLetter C D → ℕ
  | .x i => C.d i
  | .y k => C.e k
  | .z l => C.f l
  | .central m => D.modulus m

theorem collectionLetterModulus_ge_two (l : CollectionLetter C D) :
    2 ≤ collectionLetterModulus C D l := by
  cases l with
  | x i => exact C.d_ge_two i
  | y k => exact C.e_ge_two k
  | z l => exact C.f_ge_two l
  | central m =>
      change 2 ≤ D.modulus m
      have hm := D.modulus_gt_one m
      omega

def BoundedWord (word : List (CollectionLetter C D)) : Prop :=
  ∀ l, word.count l < collectionLetterModulus C D l

noncomputable def basicExponentOfBoundedWord
    (word : List (CollectionLetter C D)) (hbounded : BoundedWord C D word) :
    BasicExponent C D where
  xExp := fun i => ⟨word.count (.x i), hbounded (.x i)⟩
  yExp := fun k => ⟨word.count (.y k), hbounded (.y k)⟩
  zExp := fun l => ⟨word.count (.z l), hbounded (.z l)⟩
  centralExp := fun m => ⟨word.count (.central m), hbounded (.central m)⟩

@[simp] theorem basicExponentMultiplicity_ofBoundedWord
    (word : List (CollectionLetter C D)) (hbounded : BoundedWord C D word)
    (l : CollectionLetter C D) :
    basicExponentMultiplicity C D (basicExponentOfBoundedWord C D word hbounded) l =
      word.count l := by
  cases l <;> rfl

theorem collectionWord_basicExponentOfBoundedWord
    {word : List (CollectionLetter C D)} (hordered : OrderedWord word)
    (hbounded : BoundedWord C D word) :
    collectionWord C D (basicExponentOfBoundedWord C D word hbounded) = word := by
  have hp : List.Perm
      (collectionWord C D (basicExponentOfBoundedWord C D word hbounded))
      word := by
    apply List.perm_iff_count.mpr
    intro l
    rw [collectionWord_count, basicExponentMultiplicity_ofBoundedWord]
  exact List.eq_of_perm_of_sorted hp (collectionWord_ordered C D _) hordered

theorem basicWeight_basicExponentOfBoundedWord
    {word : List (CollectionLetter C D)} (hordered : OrderedWord word)
    (hbounded : BoundedWord C D word) :
    basicWeight C D (basicExponentOfBoundedWord C D word hbounded) =
      Certificate.weight (collectionLetterWeight C D) word := by
  rw [← weight_collectionWord C D]
  rw [collectionWord_basicExponentOfBoundedWord C D hordered hbounded]

theorem evalWord_eq_basicProduct_of_bounded
    {word : List (CollectionLetter C D)} (hordered : OrderedWord word)
    (hbounded : BoundedWord C D word) :
    Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) word =
      basicProduct C D (basicExponentOfBoundedWord C D word hbounded) := by
  let a := basicExponentOfBoundedWord C D word hbounded
  have heq : collectionWord C D a = word :=
    collectionWord_basicExponentOfBoundedWord C D hordered hbounded
  change Certificate.evalWord
      (fun l => delta G (collectionLetterValue C D l)) word = basicProduct C D a
  calc
    Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) word =
      Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) (collectionWord C D a) := by
        rw [heq]
    _ = basicProduct C D a := evalWord_collectionWord C D a

theorem generator_pow_modulus (m : Fin D.q) :
    D.generator m ^ D.modulus m = 1 := by
  apply D.equiv.injective
  rw [map_pow, GammaFourCoordinates.generator, D.equiv.apply_symm_apply]
  ext j
  by_cases hj : j = m
  · subst j
    simp []
  · simp [hj]

theorem collectionLetter_fullPower_mem_next (l : CollectionLetter C D) :
    collectionLetterValue C D l ^ collectionLetterModulus C D l ∈
      gamma G (collectionLetterWeight C D l + 1) := by
  cases l with
  | x i => exact C.x_power_mem i
  | y k => exact C.y_power_mem k
  | z l => exact C.z_power_mem l
  | central m =>
      have hpow := congrArg Subtype.val (generator_pow_modulus D m)
      change (D.generator m : G) ^ D.modulus m = 1 at hpow
      change (D.generator m : G) ^ D.modulus m ∈ gamma G 5
      rw [hpow]
      exact (gamma G 5).one_mem

/-- C4: a full power is expanded only in the next and higher layers; a
weight-four full power is the identity and has the empty certificate. -/
noncomputable def higherPowerCert (l : CollectionLetter C D) :
    Certificate.Cert (CollectionLetter C D) :=
  if collectionLetterWeight C D l < 4 then
    deltaProductCert (normalCollectionWord C D
      (collectionLetterValue C D l ^ collectionLetterModulus C D l))
  else []

theorem eval_higherPowerCert (hclass : gamma G 5 = ⊥)
    (l : CollectionLetter C D) :
    Certificate.eval
        (fun a => delta G (collectionLetterValue C D a))
        (higherPowerCert C D l) =
      delta G (collectionLetterValue C D l ^
        collectionLetterModulus C D l) := by
  unfold higherPowerCert
  split_ifs with hweight
  · rw [eval_deltaProductCert, prod_normalCollectionWord]
  · have hwle : 4 ≤ collectionLetterWeight C D l := by omega
    have hwmax : collectionLetterWeight C D l ≤ 4 := by
      cases l <;> simp [collectionLetterWeight]
    have hw : collectionLetterWeight C D l = 4 := by omega
    have hp := collectionLetter_fullPower_mem_next C D l
    rw [hw, hclass] at hp
    have hone : collectionLetterValue C D l ^
        collectionLetterModulus C D l = 1 := Subgroup.mem_bot.mp hp
    simp [hone]

theorem higherPowerCert_later (hclass : gamma G 5 = ⊥)
    (l : CollectionLetter C D) :
    Certificate.AllWords (LaterThan l) (higherPowerCert C D l) := by
  unfold higherPowerCert
  split_ifs with hweight
  · apply allWords_deltaProductCert_laterThan
    have hn2 : 2 ≤ collectionLetterWeight C D l + 1 :=
      Nat.add_le_add_right (collectionLetterWeight_pos C D l) 1
    have hn4 : collectionLetterWeight C D l + 1 ≤ 4 := by omega
    have hnormal := normalCollectionWord_weight_ge C D hn2 hn4
      (collectionLetter_fullPower_mem_next C D l)
    intro a ha
    exact collectionLetter_lt_of_weight_lt C D
      (lt_of_lt_of_le (Nat.lt_succ_self _) (hnormal a ha))
  · simp [Certificate.AllWords]

theorem minWeight_higherPowerCert (hclass : gamma G 5 = ⊥)
    (l : CollectionLetter C D) :
    Certificate.MinWeight (collectionLetterWeight C D)
      (collectionLetterWeight C D l + 1) (higherPowerCert C D l) := by
  unfold higherPowerCert
  split_ifs with hweight
  · apply minWeight_deltaProductCert
      (letterWeight := collectionLetterWeight C D)
      (n := collectionLetterWeight C D l + 1)
    · omega
    · have hn2 : 2 ≤ collectionLetterWeight C D l + 1 :=
        Nat.add_le_add_right (collectionLetterWeight_pos C D l) 1
      have hn4 : collectionLetterWeight C D l + 1 ≤ 4 := by omega
      exact normalCollectionWord_weight_ge C D hn2 hn4
        (collectionLetter_fullPower_mem_next C D l)
  · simp [Certificate.MinWeight, Certificate.AllWords]

/-- C3--C4 combined as one literal replacement certificate for a selected
full power. -/
noncomputable def fullPowerReplacement (l : CollectionLetter C D) :
    Certificate.Cert (CollectionLetter C D) :=
  higherPowerCert C D l ++
    Certificate.scale (-1) (lowerBinomialCert l
      (collectionLetterModulus C D l))

theorem eval_fullPowerReplacement (hclass : gamma G 5 = ⊥)
    (l : CollectionLetter C D) :
    Certificate.eval
        (fun a => delta G (collectionLetterValue C D a))
        (fullPowerReplacement C D l) =
      delta G (collectionLetterValue C D l) ^
        collectionLetterModulus C D l := by
  rw [fullPowerReplacement, Certificate.eval_append,
    Certificate.eval_scale, eval_higherPowerCert C D hclass,
    eval_lowerBinomialCert,
    delta_pow_eq_power_delta_sub_lower
      (collectionLetterValue C D l)
      (show 1 ≤ collectionLetterModulus C D l by
        exact (collectionLetterModulus_ge_two C D l).trans' (by omega))]
  abel

def PowerReplacementShape (selected : CollectionLetter C D)
    (word : List (CollectionLetter C D)) : Prop :=
  LaterThan selected word ∨
    ∃ k, 1 ≤ k ∧ k < collectionLetterModulus C D selected ∧
      word = List.replicate k selected

theorem allWords_lowerBinomialCert_shape (selected : CollectionLetter C D) :
    Certificate.AllWords
      (fun word => ∃ k, 1 ≤ k ∧
        k < collectionLetterModulus C D selected ∧
        word = List.replicate k selected)
      (lowerBinomialCert selected (collectionLetterModulus C D selected)) := by
  intro term hterm
  simp only [lowerBinomialCert, List.mem_map] at hterm
  rcases hterm with ⟨k, hk, rfl⟩
  refine ⟨k + 1, by omega, ?_, rfl⟩
  have hk' := Finset.mem_range.mp (Finset.mem_toList.mp hk)
  have hm := collectionLetterModulus_ge_two C D selected
  omega

theorem allWords_fullPowerReplacement_shape (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D) :
    Certificate.AllWords (PowerReplacementShape C D selected)
      (fullPowerReplacement C D selected) := by
  rw [fullPowerReplacement, Certificate.allWords_append]
  constructor
  · intro term hterm
    exact Or.inl (higherPowerCert_later C D hclass selected term hterm)
  · rw [Certificate.allWords_scale]
    intro term hterm
    exact Or.inr (allWords_lowerBinomialCert_shape C D selected term hterm)

theorem powerReplacementShape_atLeast {selected : CollectionLetter C D}
    {word : List (CollectionLetter C D)}
    (h : PowerReplacementShape C D selected word) :
    AtLeast selected word := by
  intro l hl
  rcases h with hlater | ⟨k, _hk, _hkm, rfl⟩
  · exact (hlater l hl).le
  · have : l = selected := List.eq_of_mem_replicate hl
    subst l
    exact le_rfl

theorem powerReplacementShape_count_lt {selected : CollectionLetter C D}
    {word : List (CollectionLetter C D)}
    (h : PowerReplacementShape C D selected word) :
    word.count selected < collectionLetterModulus C D selected := by
  rcases h with hlater | ⟨k, _hk, hkm, rfl⟩
  · rw [List.count_eq_zero.mpr (laterThan_not_mem hlater)]
    exact (collectionLetterModulus_ge_two C D selected).trans' (by omega)
  · simpa using hkm

theorem minWeight_fullPowerReplacement (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D) :
    Certificate.MinWeight (collectionLetterWeight C D)
      (collectionLetterWeight C D selected)
      (fullPowerReplacement C D selected) := by
  rw [fullPowerReplacement]
  change Certificate.AllWords
    (fun word => collectionLetterWeight C D selected ≤
      Certificate.weight (collectionLetterWeight C D) word) _
  rw [Certificate.allWords_append]
  constructor
  · intro term hterm
    have h := minWeight_higherPowerCert C D hclass selected term hterm
    omega
  · rw [Certificate.allWords_scale]
    exact minWeight_lowerBinomialCert
      (collectionLetterWeight C D) selected
      (collectionLetterModulus C D selected)

/-- The part of full-power reduction left after moving the linear binomial
term to the other side. -/
noncomputable def nonlinearPowerReplacement (l : CollectionLetter C D) :
    Certificate.Cert (CollectionLetter C D) :=
  higherPowerCert C D l ++ Certificate.scale (-1)
    (nonlinearLowerBinomialCert l (collectionLetterModulus C D l))

theorem eval_nonlinearPowerReplacement (hclass : gamma G 5 = ⊥)
    (l : CollectionLetter C D) :
    Certificate.eval
        (fun a => delta G (collectionLetterValue C D a))
        (nonlinearPowerReplacement C D l) =
      delta G (collectionLetterValue C D l) ^
          collectionLetterModulus C D l +
        (collectionLetterModulus C D l : ℤ) •
          delta G (collectionLetterValue C D l) := by
  rw [nonlinearPowerReplacement, Certificate.eval_append,
    Certificate.eval_scale, eval_higherPowerCert C D hclass,
    eval_nonlinearLowerBinomialCert]
  have hm := collectionLetterModulus_ge_two C D l
  have hfull := delta_pow_eq_power_delta_sub_lower
    (collectionLetterValue C D l) (by omega : 1 ≤ collectionLetterModulus C D l)
  rw [lowerBinomial_eq_linear_add_nonlinear _ hm] at hfull
  rw [hfull]
  abel

theorem allWords_nonlinearPowerReplacement_shape
    (hclass : gamma G 5 = ⊥) (selected : CollectionLetter C D) :
    Certificate.AllWords (PowerReplacementShape C D selected)
      (nonlinearPowerReplacement C D selected) := by
  rw [nonlinearPowerReplacement, Certificate.allWords_append]
  constructor
  · intro term hterm
    exact Or.inl (higherPowerCert_later C D hclass selected term hterm)
  · rw [Certificate.allWords_scale]
    intro term hterm
    simp only [nonlinearLowerBinomialCert, List.mem_map] at hterm
    rcases hterm with ⟨k, hk, rfl⟩
    refine Or.inr ⟨k + 2, by omega, ?_, rfl⟩
    have hk' := Finset.mem_range.mp (Finset.mem_toList.mp hk)
    omega

theorem minWeight_nonlinearPowerReplacement (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D) :
    Certificate.MinWeight (collectionLetterWeight C D)
      (collectionLetterWeight C D selected + 1)
      (nonlinearPowerReplacement C D selected) := by
  rw [nonlinearPowerReplacement]
  change Certificate.AllWords
    (fun word => collectionLetterWeight C D selected + 1 ≤
      Certificate.weight (collectionLetterWeight C D) word) _
  rw [Certificate.allWords_append]
  constructor
  · exact minWeight_higherPowerCert C D hclass selected
  · rw [Certificate.allWords_scale]
    intro term hterm
    have h := minWeight_nonlinearLowerBinomialCert
      (collectionLetterWeight C D) selected
      (collectionLetterModulus C D selected) term hterm
    have hw := collectionLetterWeight_pos C D selected
    omega

/-! ## Contextual full-power reduction -/

/-- Every letter in a fixed prefix is strictly earlier than `selected`. -/
def EarlierThan (selected : CollectionLetter C D)
    (word : List (CollectionLetter C D)) : Prop :=
  ∀ l ∈ word, l < selected

/-- Lexicographic order on the concrete, finite collection alphabet. -/
def CollectionExponentLT
    (smaller larger : CollectionLetter C D → ℕ) : Prop :=
  Pi.Lex (· < ·) (· < ·) smaller larger

theorem collectionExponentLT_wellFounded :
    WellFounded (CollectionExponentLT C D) := by
  exact Pi.Lex.wellFounded (· < ·) (fun _ => wellFounded_lt)

theorem collectionExponentLT_of_first_changed
    {smaller larger : CollectionLetter C D → ℕ}
    (selected : CollectionLetter C D)
    (hbefore : ∀ l, l < selected → smaller l = larger l)
    (hat : smaller selected < larger selected) :
    CollectionExponentLT C D smaller larger :=
  ⟨selected, hbefore, hat⟩

/-- The certificate produced by collecting a word whose letters are all at
least `selected`.  The impossible fallback branch makes this a total
definition; every interface theorem below assumes the intended support
hypothesis. -/
noncomputable def initialCollectCert (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    (input : List (CollectionLetter C D)) :
    Certificate.Cert (CollectionLetter C D) := by
  classical
  exact if hinput : AtLeast selected input then
      (Classical.choice
        (exists_cyclicInitialOrderedCollection C D hclass selected input hinput)).cert
    else []

theorem initialCollectCert_eval (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    {input : List (CollectionLetter C D)} (hinput : AtLeast selected input) :
    Certificate.eval
        (fun l => delta G (collectionLetterValue C D l))
        (initialCollectCert C D hclass selected input) =
      Certificate.evalWord
        (fun l => delta G (collectionLetterValue C D l)) input := by
  rw [initialCollectCert, dif_pos hinput]
  exact (Classical.choice
    (exists_cyclicInitialOrderedCollection C D hclass selected input hinput)).eval_eq

theorem initialCollectCert_ordered (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    {input : List (CollectionLetter C D)} (hinput : AtLeast selected input) :
    Certificate.AllWords OrderedWord
      (initialCollectCert C D hclass selected input) := by
  rw [initialCollectCert, dif_pos hinput]
  exact (Classical.choice
    (exists_cyclicInitialOrderedCollection C D hclass selected input hinput)).ordered

theorem initialCollectCert_minWeight (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    {input : List (CollectionLetter C D)} (hinput : AtLeast selected input) :
    Certificate.MinWeight (collectionLetterWeight C D)
      (Certificate.weight (collectionLetterWeight C D) input)
      (initialCollectCert C D hclass selected input) := by
  rw [initialCollectCert, dif_pos hinput]
  exact (Classical.choice
    (exists_cyclicInitialOrderedCollection C D hclass selected input hinput)).minWeight

theorem initialCollectCert_count_le (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    {input : List (CollectionLetter C D)} (hinput : AtLeast selected input) :
    Certificate.AllWords (fun output =>
      output.count selected ≤ input.count selected)
      (initialCollectCert C D hclass selected input) := by
  rw [initialCollectCert, dif_pos hinput]
  exact (Classical.choice
    (exists_cyclicInitialOrderedCollection C D hclass selected input hinput)).count_le

theorem initialCollectCert_atLeast (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    {input : List (CollectionLetter C D)} (hinput : AtLeast selected input) :
    Certificate.AllWords (AtLeast selected)
      (initialCollectCert C D hclass selected input) := by
  rw [initialCollectCert, dif_pos hinput]
  let result := Classical.choice
    (exists_cyclicInitialOrderedCollection C D hclass selected input hinput)
  intro term hterm l hl
  have hsupported := result.supported term hterm l hl
  rcases List.mem_cons.mp hsupported with rfl | hlater
  · exact le_rfl
  · simp only [lettersAfter, Finset.mem_sort, Finset.mem_filter,
      Finset.mem_univ, true_and] at hlater
    exact hlater.le

/-- Collect a replacement certificate inside a fixed ordered context.  The
only facts needed about the source are its support shape and minimum weight;
this common core is used both for the full replacement and for the nonlinear
remainder with its linear term removed. -/
theorem exists_contextualCollectedReplacement (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    (before suffix : List (CollectionLetter C D))
    (hbeforeOrdered : OrderedWord before)
    (hbefore : EarlierThan C D selected before)
    (hsuffix : AtLeast selected suffix)
    (source : Certificate.Cert (CollectionLetter C D)) (sourceWeight : ℕ)
    (hshape : Certificate.AllWords (PowerReplacementShape C D selected) source)
    (hsourceWeight : Certificate.MinWeight (collectionLetterWeight C D)
      sourceWeight source) :
    ∃ cert : Certificate.Cert (CollectionLetter C D),
      Certificate.eval
          (fun l => delta G (collectionLetterValue C D l)) cert =
        Certificate.evalWord
            (fun l => delta G (collectionLetterValue C D l)) before *
          Certificate.eval
            (fun l => delta G (collectionLetterValue C D l)) source *
          Certificate.evalWord
            (fun l => delta G (collectionLetterValue C D l)) suffix ∧
      Certificate.AllWords OrderedWord cert ∧
      Certificate.MinWeight (collectionLetterWeight C D)
        (Certificate.weight (collectionLetterWeight C D) before + sourceWeight +
          Certificate.weight (collectionLetterWeight C D) suffix) cert ∧
      Certificate.AllWords (fun output =>
        CollectionExponentLT C D (wordExponent C D output)
          (wordExponent C D
            (before ++ List.replicate
              (collectionLetterModulus C D selected) selected ++ suffix))) cert := by
  classical
  let value : CollectionLetter C D → ZG G :=
    fun l => delta G (collectionLetterValue C D l)
  let replacement : List (CollectionLetter C D) →
      Certificate.Cert (CollectionLetter C D) := fun word =>
    initialCollectCert C D hclass selected (word ++ suffix)
  let tailCert := Certificate.bind source replacement
  let cert := Certificate.context before [] tailCert
  have hreplacementAtLeast : ∀ term ∈ source,
      AtLeast selected (term.2 ++ suffix) := by
    intro term hterm l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact powerReplacementShape_atLeast C D (hshape term hterm) l hl
    · exact hsuffix l hl
  have htailEval : Certificate.eval value tailCert =
      Certificate.eval value source * Certificate.evalWord value suffix := by
    apply Certificate.eval_bind_mul_right value
    intro term hterm
    rw [show replacement term.2 =
        initialCollectCert C D hclass selected (term.2 ++ suffix) by rfl,
      initialCollectCert_eval C D hclass selected
        (hreplacementAtLeast term hterm), Certificate.evalWord_append]
  have htailOrdered : Certificate.AllWords OrderedWord tailCert := by
    dsimp only [tailCert]
    apply Certificate.allWords_bind (P := OrderedWord) source replacement
    intro term hterm
    exact initialCollectCert_ordered C D hclass selected
      (hreplacementAtLeast term hterm)
  have htailAtLeast : Certificate.AllWords (AtLeast selected) tailCert := by
    dsimp only [tailCert]
    apply Certificate.allWords_bind (P := AtLeast selected) source replacement
    intro term hterm
    exact initialCollectCert_atLeast C D hclass selected
      (hreplacementAtLeast term hterm)
  have htailCount : Certificate.AllWords (fun output =>
      output.count selected < collectionLetterModulus C D selected +
        suffix.count selected) tailCert := by
    dsimp only [tailCert]
    apply Certificate.allWords_bind
      (P := fun output => output.count selected <
        collectionLetterModulus C D selected + suffix.count selected)
      source replacement
    intro term hterm output houtput
    have hle := initialCollectCert_count_le C D hclass selected
      (hreplacementAtLeast term hterm) output houtput
    have hlt := powerReplacementShape_count_lt C D (hshape term hterm)
    rw [List.count_append] at hle
    omega
  have htailWeight : Certificate.MinWeight (collectionLetterWeight C D)
      (sourceWeight + Certificate.weight (collectionLetterWeight C D) suffix)
      tailCert := by
    dsimp only [tailCert]
    apply Certificate.minWeight_bind_add_right (collectionLetterWeight C D)
      source replacement hsourceWeight
    intro term hterm
    have hmin := initialCollectCert_minWeight C D hclass selected
      (hreplacementAtLeast term hterm)
    simpa only [Certificate.weight_append] using hmin
  refine ⟨cert, ?_, ?_, ?_, ?_⟩
  · simp only [cert, Certificate.eval_context, Certificate.evalWord_nil,
      mul_one]
    rw [htailEval]
    simp only [value, mul_assoc]
  · intro term hterm
    rcases List.mem_map.mp hterm with ⟨tailTerm, htailTerm, rfl⟩
    simp only [List.append_nil]
    change (before ++ tailTerm.2).Pairwise (fun a b => a ≤ b)
    rw [List.pairwise_append]
    refine ⟨hbeforeOrdered, htailOrdered tailTerm htailTerm, ?_⟩
    intro a ha b hb
    exact (hbefore a ha).le.trans (htailAtLeast tailTerm htailTerm b hb)
  · have hctx := Certificate.minWeight_context
      (collectionLetterWeight C D) before [] htailWeight
    simpa only [cert, Certificate.weight, List.map_nil, List.sum_nil,
      Nat.add_zero, Nat.add_assoc] using hctx
  · intro term hterm
    rcases List.mem_map.mp hterm with ⟨tailTerm, htailTerm, rfl⟩
    simp only [List.append_nil]
    apply collectionExponentLT_of_first_changed C D selected
    · intro l hls
      have htailZero : tailTerm.2.count l = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (not_lt_of_ge (htailAtLeast tailTerm htailTerm l hl)) hls
      have hsuffixZero : suffix.count l = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (not_lt_of_ge (hsuffix l hl)) hls
      have hne : selected ≠ l := ne_of_gt hls
      simp [wordExponent, List.count_append, htailZero, hsuffixZero,
        List.count_replicate, hne]
    · have hbeforeZero : before.count selected = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (lt_irrefl selected) (hbefore selected hl)
      have hlt := htailCount tailTerm htailTerm
      simp only [wordExponent, List.count_append, hbeforeZero,
        List.count_replicate_self, zero_add]
      exact hlt

/-- Contextual nonlinear reduction.  Its evaluation is the original full
power plus the linear binomial term; all certificate words have one extra
unit of weight beyond the selected letter. -/
theorem exists_contextualNonlinearPowerReduction (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    (before suffix : List (CollectionLetter C D))
    (hbeforeOrdered : OrderedWord before)
    (hbefore : EarlierThan C D selected before)
    (hsuffix : AtLeast selected suffix) :
    ∃ cert : Certificate.Cert (CollectionLetter C D),
      Certificate.eval
          (fun l => delta G (collectionLetterValue C D l)) cert =
        Certificate.evalWord
            (fun l => delta G (collectionLetterValue C D l))
            (before ++ List.replicate
              (collectionLetterModulus C D selected) selected ++ suffix) +
          (collectionLetterModulus C D selected : ℤ) •
            Certificate.evalWord
              (fun l => delta G (collectionLetterValue C D l))
              (before ++ [selected] ++ suffix) ∧
      Certificate.AllWords OrderedWord cert ∧
      Certificate.MinWeight (collectionLetterWeight C D)
        (Certificate.weight (collectionLetterWeight C D) before +
          (collectionLetterWeight C D selected + 1) +
          Certificate.weight (collectionLetterWeight C D) suffix) cert ∧
      Certificate.AllWords (fun output =>
        CollectionExponentLT C D (wordExponent C D output)
          (wordExponent C D
            (before ++ List.replicate
              (collectionLetterModulus C D selected) selected ++ suffix))) cert := by
  obtain ⟨cert, heval, hordered, hweight, hsmaller⟩ :=
    exists_contextualCollectedReplacement C D hclass selected before suffix
      hbeforeOrdered hbefore hsuffix (nonlinearPowerReplacement C D selected)
      (collectionLetterWeight C D selected + 1)
      (allWords_nonlinearPowerReplacement_shape C D hclass selected)
      (minWeight_nonlinearPowerReplacement C D hclass selected)
  refine ⟨cert, ?_, hordered, hweight, hsmaller⟩
  rw [heval, eval_nonlinearPowerReplacement C D hclass]
  simp only [Certificate.evalWord_append,
    Certificate.evalWord_cons, Certificate.evalWord_nil, mul_one]
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  simp [Certificate.evalWord]

/-- C5--C8: replace one complete cyclic power inside an ordered context,
collect only the suffix beginning at the selected letter, and retain the
fixed earlier prefix.  Every output is ordered, has the required weight, and
has a strictly smaller first-coordinate lexicographic exponent vector. -/
theorem exists_contextualPowerReduction (hclass : gamma G 5 = ⊥)
    (selected : CollectionLetter C D)
    (before suffix : List (CollectionLetter C D))
    (hbeforeOrdered : OrderedWord before)
    (hbefore : EarlierThan C D selected before)
    (hsuffix : AtLeast selected suffix) :
    ∃ cert : Certificate.Cert (CollectionLetter C D),
      Certificate.eval
          (fun l => delta G (collectionLetterValue C D l)) cert =
        Certificate.evalWord
          (fun l => delta G (collectionLetterValue C D l))
          (before ++ List.replicate (collectionLetterModulus C D selected)
            selected ++ suffix) ∧
      Certificate.AllWords OrderedWord cert ∧
      Certificate.MinWeight (collectionLetterWeight C D)
        (Certificate.weight (collectionLetterWeight C D) before +
          collectionLetterWeight C D selected +
          Certificate.weight (collectionLetterWeight C D) suffix) cert ∧
      Certificate.AllWords (fun output =>
        CollectionExponentLT C D (wordExponent C D output)
          (wordExponent C D
            (before ++ List.replicate
              (collectionLetterModulus C D selected) selected ++ suffix))) cert := by
  classical
  let value : CollectionLetter C D → ZG G :=
    fun l => delta G (collectionLetterValue C D l)
  let replacement : List (CollectionLetter C D) →
      Certificate.Cert (CollectionLetter C D) := fun word =>
    initialCollectCert C D hclass selected (word ++ suffix)
  let tailCert := Certificate.bind (fullPowerReplacement C D selected) replacement
  let cert := Certificate.context before [] tailCert
  have hshape := allWords_fullPowerReplacement_shape C D hclass selected
  have hreplacementAtLeast : ∀ term ∈ fullPowerReplacement C D selected,
      AtLeast selected (term.2 ++ suffix) := by
    intro term hterm l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact powerReplacementShape_atLeast C D (hshape term hterm) l hl
    · exact hsuffix l hl
  have htailEval : Certificate.eval value tailCert =
      Certificate.eval value (fullPowerReplacement C D selected) *
        Certificate.evalWord value suffix := by
    apply Certificate.eval_bind_mul_right value
    intro term hterm
    rw [show replacement term.2 =
        initialCollectCert C D hclass selected (term.2 ++ suffix) by rfl,
      initialCollectCert_eval C D hclass selected
        (hreplacementAtLeast term hterm), Certificate.evalWord_append]
  have htailOrdered : Certificate.AllWords OrderedWord tailCert := by
    dsimp only [tailCert]
    apply Certificate.allWords_bind (P := OrderedWord)
      (fullPowerReplacement C D selected) replacement
    intro term hterm
    exact initialCollectCert_ordered C D hclass selected
      (hreplacementAtLeast term hterm)
  have htailAtLeast : Certificate.AllWords (AtLeast selected) tailCert := by
    dsimp only [tailCert]
    apply Certificate.allWords_bind (P := AtLeast selected)
      (fullPowerReplacement C D selected) replacement
    intro term hterm
    exact initialCollectCert_atLeast C D hclass selected
      (hreplacementAtLeast term hterm)
  have htailCount : Certificate.AllWords (fun output =>
      output.count selected < collectionLetterModulus C D selected +
        suffix.count selected) tailCert := by
    dsimp only [tailCert]
    apply Certificate.allWords_bind
      (P := fun output => output.count selected <
        collectionLetterModulus C D selected + suffix.count selected)
      (fullPowerReplacement C D selected) replacement
    intro term hterm output houtput
    have hle := initialCollectCert_count_le C D hclass selected
      (hreplacementAtLeast term hterm) output houtput
    have hlt := powerReplacementShape_count_lt C D (hshape term hterm)
    rw [List.count_append] at hle
    omega
  have htailWeight : Certificate.MinWeight (collectionLetterWeight C D)
      (collectionLetterWeight C D selected +
        Certificate.weight (collectionLetterWeight C D) suffix) tailCert := by
    dsimp only [tailCert]
    apply Certificate.minWeight_bind_add_right (collectionLetterWeight C D)
      (fullPowerReplacement C D selected) replacement
      (minWeight_fullPowerReplacement C D hclass selected)
    intro term hterm
    have hmin := initialCollectCert_minWeight C D hclass selected
      (hreplacementAtLeast term hterm)
    simpa only [Certificate.weight_append] using hmin
  refine ⟨cert, ?_, ?_, ?_, ?_⟩
  · simp only [cert, Certificate.eval_context, Certificate.evalWord_nil,
      mul_one]
    rw [htailEval, eval_fullPowerReplacement C D hclass]
    simp [value, Certificate.evalWord]
  · intro term hterm
    rcases List.mem_map.mp hterm with ⟨tailTerm, htailTerm, rfl⟩
    simp only [List.append_nil]
    change (before ++ tailTerm.2).Pairwise (fun a b => a ≤ b)
    rw [List.pairwise_append]
    refine ⟨hbeforeOrdered, htailOrdered tailTerm htailTerm, ?_⟩
    intro a ha b hb
    exact (hbefore a ha).le.trans (htailAtLeast tailTerm htailTerm b hb)
  · have hctx := Certificate.minWeight_context
      (collectionLetterWeight C D) before [] htailWeight
    simpa only [cert, Certificate.weight, List.map_nil, List.sum_nil,
      Nat.add_zero, Nat.add_assoc] using hctx
  · intro term hterm
    rcases List.mem_map.mp hterm with ⟨tailTerm, htailTerm, rfl⟩
    simp only [List.append_nil]
    apply collectionExponentLT_of_first_changed C D selected
    · intro l hls
      have htailZero : tailTerm.2.count l = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (not_lt_of_ge (htailAtLeast tailTerm htailTerm l hl)) hls
      have hsuffixZero : suffix.count l = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (not_lt_of_ge (hsuffix l hl)) hls
      have hne : selected ≠ l := ne_of_gt hls
      simp [wordExponent, List.count_append, htailZero, hsuffixZero,
        List.count_replicate, hne]
    · have hbeforeZero : before.count selected = 0 := by
        rw [List.count_eq_zero]
        intro hl
        exact (lt_irrefl selected) (hbefore selected hl)
      have hlt := htailCount tailTerm htailTerm
      simp only [wordExponent, List.count_append, hbeforeZero,
        List.count_replicate_self, zero_add]
      exact hlt

/-- An ordered word whose letters are all at least `selected` consists of
all of its `selected` copies followed by strictly later letters. -/
theorem orderedWord_atLeast_decompose (selected : CollectionLetter C D) :
    ∀ word : List (CollectionLetter C D), OrderedWord word →
      AtLeast selected word →
      ∃ suffix, word = List.replicate (word.count selected) selected ++ suffix ∧
        LaterThan selected suffix := by
  intro word hordered hatLeast
  induction word with
  | nil => exact ⟨[], by simp, by simp [LaterThan]⟩
  | cons head tail ih =>
      change (head :: tail).Pairwise (fun a b => a ≤ b) at hordered
      have hparts := List.pairwise_cons.mp hordered
      have htailAtLeast : AtLeast selected tail := by
        intro l hl
        exact hatLeast l (by simp [hl])
      by_cases hhead : head = selected
      · subst head
        obtain ⟨suffix, hsuffix, hlater⟩ := ih hparts.2 htailAtLeast
        refine ⟨suffix, ?_, hlater⟩
        calc
          selected :: tail =
              selected :: (List.replicate (tail.count selected) selected ++ suffix) :=
            congrArg (selected :: ·) hsuffix
          _ = List.replicate (tail.count selected + 1) selected ++ suffix := by
            rw [List.replicate_succ]
            rfl
          _ = List.replicate ((selected :: tail).count selected) selected ++ suffix := by
            rw [List.count_cons_self]
      · have hselHead : selected < head :=
          lt_of_le_of_ne (hatLeast head (by simp)) (Ne.symm hhead)
        have hnotmem : selected ∉ head :: tail := by
          intro hmem
          rcases List.mem_cons.mp hmem with heq | htail
          · exact hhead heq.symm
          · exact (not_lt_of_ge (hparts.1 selected htail)) hselHead
        refine ⟨head :: tail, ?_, ?_⟩
        · rw [List.count_eq_zero.mpr hnotmem]
          rfl
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact hselHead
          · exact hselHead.trans_le (hparts.1 l hl)

/-- Split an arbitrary ordered word into its strictly earlier prefix, its
complete block of `selected` copies, and its strictly later suffix. -/
theorem orderedWord_decompose (selected : CollectionLetter C D) :
    ∀ word : List (CollectionLetter C D), OrderedWord word →
      ∃ before suffix,
        word = before ++ List.replicate (word.count selected) selected ++ suffix ∧
        OrderedWord before ∧ EarlierThan C D selected before ∧
        LaterThan selected suffix := by
  intro word hordered
  induction word with
  | nil => exact ⟨[], [], by simp, by simp [OrderedWord], by simp [EarlierThan],
      by simp [LaterThan]⟩
  | cons head tail ih =>
      change (head :: tail).Pairwise (fun a b => a ≤ b) at hordered
      have hparts := List.pairwise_cons.mp hordered
      by_cases hhead : head < selected
      · obtain ⟨before, suffix, htail, hbeforeOrdered, hbefore, hsuffix⟩ :=
          ih hparts.2
        refine ⟨head :: before, suffix, ?_, ?_, ?_, hsuffix⟩
        · have hne : head ≠ selected := ne_of_lt hhead
          have hcount : (head :: tail).count selected = tail.count selected := by
            simp [hne]
          calc
            head :: tail = head ::
                (before ++ List.replicate (tail.count selected) selected ++ suffix) :=
              congrArg (head :: ·) htail
            _ = (head :: before) ++
                List.replicate (tail.count selected) selected ++ suffix := by rfl
            _ = (head :: before) ++
                List.replicate ((head :: tail).count selected) selected ++ suffix := by
              rw [hcount]
        · change (head :: before).Pairwise (fun a b => a ≤ b)
          apply List.pairwise_cons.mpr
          refine ⟨?_, hbeforeOrdered⟩
          intro l hl
          apply hparts.1 l
          rw [htail]
          simp [hl]
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact hhead
          · exact hbefore l hl
      · have hselHead : selected ≤ head := le_of_not_gt hhead
        have hall : AtLeast selected (head :: tail) := by
          intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact hselHead
          · exact hselHead.trans (hparts.1 l hl)
        obtain ⟨suffix, hsuffix, hlater⟩ :=
          orderedWord_atLeast_decompose C D selected (head :: tail) hordered hall
        exact ⟨[], suffix, by simpa using hsuffix, by simp [OrderedWord],
          by simp [EarlierThan], hlater⟩

/-- C7 in its directly reusable form: every overfull coordinate of an
ordered word can be reduced to a finite ordered certificate with strictly
smaller exponent vectors.  C8 is the displayed exact weight loss. -/
theorem exists_orderedPowerReduction (hclass : gamma G 5 = ⊥)
    (word : List (CollectionLetter C D)) (hordered : OrderedWord word)
    (selected : CollectionLetter C D)
    (hoverfull : collectionLetterModulus C D selected ≤ word.count selected) :
    ∃ cert : Certificate.Cert (CollectionLetter C D),
      Certificate.eval
          (fun l => delta G (collectionLetterValue C D l)) cert =
        Certificate.evalWord
          (fun l => delta G (collectionLetterValue C D l)) word ∧
      Certificate.AllWords OrderedWord cert ∧
      Certificate.MinWeight (collectionLetterWeight C D)
        (Certificate.weight (collectionLetterWeight C D) word -
          (collectionLetterModulus C D selected - 1) *
            collectionLetterWeight C D selected) cert ∧
      Certificate.AllWords (fun output =>
        CollectionExponentLT C D (wordExponent C D output)
          (wordExponent C D word)) cert := by
  obtain ⟨before, after, hword, hbeforeOrdered, hbefore, hafter⟩ :=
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
  have hnm : m + (n - m) = n := Nat.add_sub_of_le hoverfull
  have hword' :
      word = before ++ List.replicate m selected ++ suffix := by
    rw [hword]
    change before ++ List.replicate n selected ++ after = _
    rw [← hnm, List.replicate_add]
    simp only [suffix, List.append_assoc]
  obtain ⟨cert, heval, hcertOrdered, hcertWeight, hcertSmaller⟩ :=
    exists_contextualPowerReduction C D hclass selected before suffix
      hbeforeOrdered hbefore hsuffix
  refine ⟨cert, heval.trans ?_, hcertOrdered, ?_, ?_⟩
  · rw [hword']
  · intro term hterm
    have hw := hcertWeight term hterm
    have hweightEq :
        Certificate.weight (collectionLetterWeight C D) before +
            collectionLetterWeight C D selected +
            Certificate.weight (collectionLetterWeight C D) suffix =
          Certificate.weight (collectionLetterWeight C D) word -
            (m - 1) * collectionLetterWeight C D selected := by
      have hm := collectionLetterModulus_ge_two C D selected
      have hm1 : 1 ≤ m := by simpa only [m] using hm.trans' (by omega)
      have hmEq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      have hmul : m * collectionLetterWeight C D selected =
          (m - 1) * collectionLetterWeight C D selected +
            collectionLetterWeight C D selected := by
        calc
          m * collectionLetterWeight C D selected =
              ((m - 1) + 1) * collectionLetterWeight C D selected := by
            rw [← hmEq]
          _ = (m - 1) * collectionLetterWeight C D selected +
              collectionLetterWeight C D selected := by
            rw [Nat.add_mul, one_mul]
      have htotal :
          Certificate.weight (collectionLetterWeight C D) word =
            (m - 1) * collectionLetterWeight C D selected +
              (Certificate.weight (collectionLetterWeight C D) before +
                collectionLetterWeight C D selected +
                Certificate.weight (collectionLetterWeight C D) suffix) := by
        rw [hword']
        rw [Certificate.weight_append, Certificate.weight_append]
        simp only [Certificate.weight, List.map_replicate, List.sum_replicate]
        rw [Nat.nsmul_eq_mul, hmul]
        omega
      rw [htotal]
      exact (Nat.add_sub_cancel_left _ _).symm
    rw [← hweightEq]
    exact hw
  · intro term hterm
    have h := hcertSmaller term hterm
    simpa only [hword'] using h

end CyclicCoordinates

end Tahara
