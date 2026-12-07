import GammaFour.Conventions

namespace GammaFour

variable {G H : Type*} [Group G] [Group H]

theorem lowerCentralSeries_map_eq_of_surjective (f : G →* H)
    (hf : Function.Surjective f) (n : ℕ) :
    (lowerCentralSeries G n).map f = lowerCentralSeries H n := by
  induction n with
  | zero => exact Subgroup.map_top_of_surjective f hf
  | succ n ih =>
    change (⁅lowerCentralSeries G n, (⊤ : Subgroup G)⁆).map f =
      ⁅lowerCentralSeries H n, (⊤ : Subgroup H)⁆
    rw [Subgroup.map_commutator, ih, Subgroup.map_top_of_surjective f hf]

theorem lowerCentralSeries_quotient_eq_bot (n : ℕ) :
    lowerCentralSeries (G ⧸ lowerCentralSeries G n) n = ⊥ := by
  rw [← lowerCentralSeries_map_eq_of_surjective _ (QuotientGroup.mk'_surjective _) n]
  exact QuotientGroup.map_mk'_self _

theorem gamma_map_le (f : G →* H) (n : ℕ) :
    (gamma G n).map f ≤ gamma H n := lowerCentralSeries.map f (n - 1)

theorem gamma_map_eq_of_surjective (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    (gamma G n).map f = gamma H n :=
  lowerCentralSeries_map_eq_of_surjective f hf (n - 1)

theorem gamma_quotient_eq_bot (n : ℕ) :
    letI := Tahara.gamma_normal (G := G) n
    gamma (G ⧸ gamma G n) n = ⊥ := by
  letI := Tahara.gamma_normal (G := G) n
  rw [← gamma_map_eq_of_surjective (QuotientGroup.mk' (gamma G n))
    (QuotientGroup.mk'_surjective _) n]
  simp

theorem classThree_subgroup (h4 : gamma G 4 = ⊥) (S : Subgroup G) :
    gamma S 4 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have h := gamma_map_le S.subtype 4 (Subgroup.mem_map_of_mem _ hx)
  rw [h4, Subgroup.mem_bot] at h
  exact Subtype.ext h

theorem classThree_isNilpotent (h4 : gamma G 4 = ⊥) : Group.IsNilpotent G :=
  nilpotent_iff_lowerCentralSeries.mpr ⟨3, h4⟩

theorem classFour_of_classThree (h4 : gamma G 4 = ⊥) : gamma G 5 = ⊥ :=
  le_antisymm (h4 ▸ Tahara.gamma_antitone (by decide : 4 ≤ 5)) bot_le

end GammaFour
