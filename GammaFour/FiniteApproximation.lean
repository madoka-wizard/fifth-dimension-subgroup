import Mathlib.GroupTheory.FiniteAbelian.Basic
import GammaFour.CentralSeries
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic

/-!
Finite quotients of finitely generated nilpotent groups.

We use finite-index subgroups as separators. Normal cores turn them into
finite quotient groups when required. The abelian case uses finite characters
of individual coordinates in Mathlib's structure theorem.
-/

namespace GammaFour.FiniteApproximation

open Subgroup

universe u

def SeparatedByFiniteIndex (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ H : Subgroup G, H.FiniteIndex ∧ g ∉ H

private theorem finite_index_comap {G H : Type*} [Group G] [Group H]
    (f : G →* H) {K : Subgroup H} (hK : K.FiniteIndex) : (K.comap f).FiniteIndex := by
  constructor
  rw [Subgroup.index_comap]
  exact fun h => hK.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h)

/-- A nonzero element of a finitely generated abelian group has a nonzero
image under a character with finite target. -/
theorem finite_character {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    {a : A} (ha : a ≠ 0) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B), ∃ f : A →+ B, f a ≠ 0 := by
  classical
  obtain ⟨n, ι, instι, p, hp, e, ⟨E⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod A
  by_cases hfree : (E a).1 = 0
  · have htor : (E a).2 ≠ 0 := by
      intro hz
      apply ha
      apply E.injective
      simpa only [map_zero, Prod.mk_zero_zero] using Prod.ext hfree hz
    obtain ⟨i, hi⟩ : ∃ i, (E a).2 i ≠ 0 := by
      contrapose! htor
      exact DFinsupp.ext htor
    let f : A →+ ZMod (p i ^ e i) :=
      { toFun := fun x => (E x).2 i
        map_zero' := by simp
        map_add' := by intros; simp }
    have : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    exact ⟨ZMod (p i ^ e i), inferInstance, inferInstance, f, hi⟩
  · obtain ⟨i, hi⟩ : ∃ i, (E a).1 i ≠ 0 := by
      contrapose! hfree
      exact Finsupp.ext hfree
    let m := ((E a).1 i).natAbs + 1
    have hm : NeZero m := ⟨by dsimp [m]; omega⟩
    let f : A →+ ZMod m :=
      { toFun := fun x => ((E x).1 i : ZMod m)
        map_zero' := by simp
        map_add' := by intros; simp }
    refine ⟨ZMod m, inferInstance, inferInstance, f, ?_⟩
    intro hf
    have hd : (m : ℤ) ∣ (E a).1 i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hf
    have hb := Int.natAbs_le_of_dvd_ne_zero hd hi
    rw [Int.natAbs_natCast] at hb
    dsimp [m] at hb
    omega

theorem abelian_separated (A : Type*) [CommGroup A] [Group.FG A] :
    SeparatedByFiniteIndex A := by
  intro a ha
  obtain ⟨B, instB, finiteB, f, hf⟩ := finite_character
    (a := Additive.ofMul a) (by exact ha)
  let χ : A →* Multiplicative B := f.toMultiplicativeRight
  exact ⟨χ.ker, inferInstance, fun h => hf (show f (Additive.ofMul a) = 0 from h)⟩

private theorem last_central {G : Type*} [Group G] {k : ℕ}
    (hk : lowerCentralSeries G (k + 1) = ⊥) : lowerCentralSeries G k ≤ center G := by
  have hc : ⁅lowerCentralSeries G k, (⊤ : Subgroup G)⁆ = ⊥ := hk
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc)

private theorem bracket_mem {G : Type*} [Group G] {k : ℕ}
    {x : G} (hx : x ∈ lowerCentralSeries G k) (y : G) :
    ⁅x, y⁆ ∈ lowerCentralSeries G (k + 1) :=
  Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)

private theorem bracket_mul_first {G : Type*} [Group G] (x y z : G)
    (hc : ⁅y, z⁆ ∈ center G) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  have hcomm := Subgroup.mem_center_iff.mp hc x
  simp only [commutatorElement_def] at hcomm ⊢
  calc
    (x * y) * z * (x * y)⁻¹ * z⁻¹ = x * (y * z * y⁻¹ * z⁻¹) * z * x⁻¹ * z⁻¹ := by group
    _ = (y * z * y⁻¹ * z⁻¹) * x * z * x⁻¹ * z⁻¹ := by rw [← hcomm]
    _ = (x * z * x⁻¹ * z⁻¹) * (y * z * y⁻¹ * z⁻¹) := by
      simpa only [commutatorElement_def, mul_assoc] using
        (Subgroup.mem_center_iff.mp hc ⁅x, z⁆).symm

private theorem bracket_mul_second {G : Type*} [Group G] (x y z : G)
    (hc : ⁅x, z⁆ ∈ center G) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  calc
    ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
      simp only [commutatorElement_def]; group
    _ = ⁅x, y⁆ * ⁅x, z⁆ := by
      rw [Subgroup.mem_center_iff.mp hc y, mul_inv_cancel_right]

private def lastBracket {G : Type*} [Group G] {k : ℕ}
    (hk : lowerCentralSeries G (k + 2) = ⊥) (x : lowerCentralSeries G k) :
    G →* lowerCentralSeries G (k + 1) where
  toFun y := ⟨⁅(x : G), y⁆, bracket_mem x.property y⟩
  map_one' := by ext; simp
  map_mul' y z := by
    apply Subtype.ext
    exact bracket_mul_second _ _ _ (last_central hk (bracket_mem x.property z))

/-- Lift finitely many generators of an image under a quotient map. -/
private theorem lift_generators {G : Type*} [Group G] (H N : Subgroup G) [N.Normal]
    (hfg : (H.map (QuotientGroup.mk' N)).FG) :
    ∃ S : Set G, S.Finite ∧ S ⊆ H ∧ H ≤ closure S ⊔ N := by
  classical
  let π := QuotientGroup.mk' N
  obtain ⟨T, hT, hTf⟩ := (Subgroup.fg_iff _).mp hfg
  have hlift (t : T) : ∃ x : G, x ∈ H ∧ π x = t := by
    have ht : (t : G ⧸ N) ∈ H.map π := hT ▸ subset_closure t.property
    exact ht
  choose x hx hxπ using hlift
  have : Finite T := hTf.to_subtype
  refine ⟨Set.range x, Set.finite_range x, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact hx t
  · have himage : π '' Set.range x = T := by
      ext t
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        rw [hxπ]; exact s.property
      · intro ht
        exact ⟨x ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, hxπ ⟨t, ht⟩⟩
    have heq : H.map π = (closure (Set.range x)).map π := by
      rw [MonoidHom.map_closure, himage, hT]
    calc
      H ≤ (H.map π).comap π := le_comap_map _ _
      _ = closure (Set.range x) ⊔ N := by
        rw [heq, comap_map_eq, QuotientGroup.ker_mk']

/-- Commutation modulo a subgroup is checked on generators of a central layer. -/
private theorem bracket_from_generators {G : Type*} [Group G] {k : ℕ}
    (hk : lowerCentralSeries G (k + 2) = ⊥) {S : Set G}
    (hS : S ⊆ lowerCentralSeries G k)
    (hgen : lowerCentralSeries G k ≤ closure S ⊔ lowerCentralSeries G (k + 1))
    (B : Subgroup G) (y : G) (hy : ∀ s ∈ S, ⁅s, y⁆ ∈ B) :
    ∀ x ∈ lowerCentralSeries G k, ⁅x, y⁆ ∈ B := by
  let T : Subgroup G :=
    { carrier := {x | x ∈ lowerCentralSeries G k ∧ ⁅x, y⁆ ∈ B}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := by
        rintro a b ⟨ha, haB⟩ ⟨hb, hbB⟩
        refine ⟨mul_mem ha hb, ?_⟩
        rw [bracket_mul_first _ _ _ (last_central hk (bracket_mem hb y))]
        exact B.mul_mem haB hbB
      inv_mem' := by
        rintro a ⟨ha, haB⟩
        refine ⟨inv_mem ha, ?_⟩
        have he := bracket_mul_first a⁻¹ a y (last_central hk (bracket_mem ha y))
        simp only [inv_mul_cancel, commutatorElement_one_left] at he
        have hi : ⁅a⁻¹, y⁆ = ⁅a, y⁆⁻¹ := eq_inv_of_mul_eq_one_left he.symm
        rw [hi]; exact B.inv_mem haB }
  have hST : closure S ≤ T := (closure_le _).mpr fun s hs => ⟨hS hs, hy s hs⟩
  have hNT : lowerCentralSeries G (k + 1) ≤ T := by
    intro z hz
    refine ⟨lowerCentralSeries_antitone (Nat.le_succ k) hz, ?_⟩
    have hc := last_central hk hz
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hc y).symm]
    exact B.one_mem
  exact fun x hx => ((sup_le hST hNT) (hgen hx)).2

private theorem last_layer_generators {G : Type*} [Group G] {k : ℕ}
    (hk : lowerCentralSeries G (k + 2) = ⊥) {S X : Set G}
    (hS : S ⊆ lowerCentralSeries G k)
    (hgen : lowerCentralSeries G k ≤ closure S ⊔ lowerCentralSeries G (k + 1))
    (hX : closure X = ⊤) :
    lowerCentralSeries G (k + 1) = closure (Set.image2 (fun s x : G => ⁅s, x⁆) S X) := by
  let B := closure (Set.image2 (fun s x : G => ⁅s, x⁆) S X)
  apply le_antisymm
  · change ⁅lowerCentralSeries G k, (⊤ : Subgroup G)⁆ ≤ B
    rw [commutator_le]
    intro a ha y _
    apply bracket_from_generators hk hS hgen B y _ a ha
    intro s hs
    let f := (lowerCentralSeries G (k + 1)).subtype.comp (lastBracket hk ⟨s, hS hs⟩)
    have hXB : closure X ≤ B.comap f := (closure_le _).mpr fun x hx =>
      subset_closure (Set.mem_image2_of_mem hs hx)
    rw [hX] at hXB
    exact hXB (mem_top y)
  · apply (closure_le _).mpr
    rintro _ ⟨s, hs, x, _, rfl⟩
    exact bracket_mem (hS hs) x

/-- The final nontrivial lower-central layer of a finitely generated group
is finitely generated. -/
theorem last_layer_fg : ∀ (k : ℕ) (G : Type u) [Group G] [Group.FG G],
    lowerCentralSeries G (k + 1) = ⊥ → (lowerCentralSeries G k).FG
  | 0, G, _, _, _ => Group.fg_def.mp inferInstance
  | k + 1, G, _, _, hk => by
    let N := lowerCentralSeries G (k + 1)
    have hfg := last_layer_fg k (G ⧸ N) (lowerCentralSeries_quotient_eq_bot (G := G) (k + 1))
    rw [← lowerCentralSeries_map_eq_of_surjective _ (QuotientGroup.mk'_surjective N) k] at hfg
    obtain ⟨S, hSf, hS, hgen⟩ := lift_generators (lowerCentralSeries G k) N hfg
    obtain ⟨X, hX, hXf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
    rw [last_layer_generators hk hS hgen hX]
    exact (Subgroup.fg_iff _).mpr ⟨_, rfl, hSf.image2 _ hXf⟩

private theorem separated_step {k : ℕ}
    (ih : ∀ (Q : Type u) [Group Q] [Group.FG Q],
      lowerCentralSeries Q (k + 1) = ⊥ → SeparatedByFiniteIndex Q)
    (G : Type u) [Group G] [Group.FG G]
    (hk : lowerCentralSeries G (k + 2) = ⊥) : SeparatedByFiniteIndex G := by
  intro g hg
  let A := lowerCentralSeries G (k + 1)
  have hcentral : A ≤ center G := last_central hk
  have hfgA : Group.FG A := (Group.fg_iff_subgroup_fg A).mpr (last_layer_fg (k + 1) G hk)
  letI : CommGroup A :=
    { inferInstanceAs (Group A) with
      mul_comm := fun a b => Subtype.ext (mem_center_iff.mp (hcentral a.property) b).symm }
  obtain ⟨K, hKfinite, havoid⟩ : ∃ K : Subgroup A,
      K.FiniteIndex ∧ ∀ h : g ∈ A, (⟨g, h⟩ : A) ∉ K := by
    by_cases h : g ∈ A
    · obtain ⟨K, hfin, hnot⟩ := abelian_separated A ⟨g, h⟩
        (fun he => hg (congrArg Subtype.val he))
      exact ⟨K, hfin, fun _ => hnot⟩
    · exact ⟨⊤, inferInstance, fun h' => (h h').elim⟩
  let B : Subgroup G := K.map A.subtype
  have hBcentral : B ≤ center G := (map_subtype_le K).trans hcentral
  have hBnormal : B.Normal := by
    constructor
    intro b hb x
    rw [mem_center_iff.mp (hBcentral hb) x, mul_inv_cancel_right]
    exact hb
  have hnotB : g ∉ B := by
    rintro ⟨a, ha, rfl⟩
    exact havoid a.property ha
  have hfgQ := last_layer_fg k (G ⧸ A) (lowerCentralSeries_quotient_eq_bot (G := G) (k + 1))
  rw [← lowerCentralSeries_map_eq_of_surjective _ (QuotientGroup.mk'_surjective A) k] at hfgQ
  obtain ⟨S, hSf, hS, hgenerate⟩ := lift_generators (lowerCentralSeries G k) A hfgQ
  have : Finite S := hSf.to_subtype
  let U : Subgroup G := ⨅ s : S, K.comap (lastBracket hk ⟨s, hS s.property⟩)
  have hUfinite : U.FiniteIndex := finiteIndex_iInf fun s => finite_index_comap _ hKfinite
  have hcommU (y : U) (s : S) : ⁅(s : G), (y : G)⁆ ∈ B := by
    refine ⟨lastBracket hk ⟨s, hS s.property⟩ y, ?_, rfl⟩
    exact (mem_iInf.mp y.property s)
  by_cases hgu : g ∈ U
  · let N := B.subgroupOf U
    have hNnormal : N.Normal := hBnormal.subgroupOf U
    have hsmall : lowerCentralSeries U (k + 1) ≤ N := by
      change ⁅lowerCentralSeries U k, (⊤ : Subgroup U)⁆ ≤ N
      rw [commutator_le]
      intro a ha y _
      have haG : (a : G) ∈ lowerCentralSeries G k :=
        lowerCentralSeries.map U.subtype k (Subgroup.mem_map_of_mem U.subtype ha)
      change ⁅(a : G), (y : G)⁆ ∈ B
      exact bracket_from_generators hk hS hgenerate B y
        (fun s hs => hcommU y ⟨s, hs⟩) a haG
    have hquot : lowerCentralSeries (U ⧸ N) (k + 1) = ⊥ := by
      rw [← lowerCentralSeries_map_eq_of_surjective _ (QuotientGroup.mk'_surjective N) (k + 1)]
      apply le_antisymm _ bot_le
      rw [map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk']
      exact hsmall
    have hnonzero : QuotientGroup.mk' N ⟨g, hgu⟩ ≠ 1 := by
      rw [QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq_one_iff]
      exact hnotB
    obtain ⟨V, hVfinite, hnotV⟩ := ih (U ⧸ N) hquot _ hnonzero
    let L := V.comap (QuotientGroup.mk' N)
    have hLfinite : L.FiniteIndex := finite_index_comap _ hVfinite
    refine ⟨L.map U.subtype, ?_, ?_⟩
    · constructor
      rw [index_map_subtype]
      exact mul_ne_zero hLfinite.index_ne_zero hUfinite.index_ne_zero
    · rintro ⟨x, hx, hxg⟩
      have he : x = (⟨g, hgu⟩ : U) := Subtype.ext hxg
      subst x
      exact hnotV hx
  · exact ⟨U, hUfinite, hgu⟩

/-- Residual finiteness, expressed by finite-index separators. -/
theorem separated_of_series : ∀ (c : ℕ) (G : Type u) [Group G] [Group.FG G],
    lowerCentralSeries G c = ⊥ → SeparatedByFiniteIndex G
  | 0, G, _, _, h => by
    intro g hg
    exact (hg (mem_bot.mp (h ▸ mem_top g))).elim
  | 1, G, _, _, h => by
    have hc : (⊤ : Subgroup G) ≤ center G := last_central h
    letI : CommGroup G :=
      { inferInstanceAs (Group G) with
        mul_comm := fun a b => (mem_center_iff.mp (hc (mem_top a)) b).symm }
    exact abelian_separated G
  | c + 2, G, _, _, h => separated_step (separated_of_series (c + 1)) G h

theorem nilpotent_separated (G : Type u) [Group G] [Group.FG G]
    (hG : Group.IsNilpotent G) : SeparatedByFiniteIndex G := by
  obtain ⟨c, hc⟩ := nilpotent_iff_lowerCentralSeries.mp hG
  exact separated_of_series c G hc

/-- Passing to the normal core gives an actual finite quotient separating `g`. -/
theorem finite_normal_separator (G : Type u) [Group G] [Group.FG G]
    (hG : Group.IsNilpotent G) {g : G} (hg : g ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N := by
  obtain ⟨H, hH, hgH⟩ := nilpotent_separated G hG g hg
  exact ⟨H.normalCore, inferInstance, inferInstance, fun h => hgH (H.normalCore_le h)⟩

end GammaFour.FiniteApproximation
