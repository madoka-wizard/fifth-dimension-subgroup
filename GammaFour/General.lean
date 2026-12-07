import GammaFour.Main
import GammaFour.FiniteGeneration
import GammaFour.FiniteApproximation

namespace GammaFour

universe u

/-- Finite quotients detect `D₅` in a finitely generated group of class at
most three. -/
theorem dimension_five_eq_bot_of_fg_class_three_of_finite
    (hfinite : ∀ (Q : Type u) [Group Q] [Finite Q],
      dimensionSubgroup Q 5 ≤ gamma Q 4) (G : Type u) [Group G] [Group.FG G]
    (h4 : gamma G 4 = ⊥) : dimensionSubgroup G 5 = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨N, hNnormal, hNfinite, hgN⟩ :=
    FiniteApproximation.finite_normal_separator G (classThree_isNilpotent h4) hne
  have h4Q : gamma (G ⧸ N) 4 = ⊥ := by
    rw [← gamma_map_eq_of_surjective (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N) 4, h4, Subgroup.map_bot]
  have hmem := hfinite (G ⧸ N)
    (map_mem_dimensionSubgroup (QuotientGroup.mk' N) 5 hg)
  rw [h4Q, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  exact hgN hmem

/-- Remove finite generation using a finite augmentation witness. -/
theorem dimension_five_eq_bot_of_class_three_of_finite
    (hfinite : ∀ (Q : Type u) [Group Q] [Finite Q],
      dimensionSubgroup Q 5 ≤ gamma Q 4) (G : Type u) [Group G]
    (h4 : gamma G 4 = ⊥) : dimensionSubgroup G 5 = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  obtain ⟨S, hS, hmem⟩ := exists_finitely_generated_dimension_witness (by decide : 5 ≠ 0) hg
  have heq := dimension_five_eq_bot_of_fg_class_three_of_finite hfinite (Subgroup.closure (S : Set G))
    (classThree_subgroup h4 _)
  rw [heq, Subgroup.mem_bot] at hmem
  exact congrArg Subtype.val hmem

/-- The inclusion for finite groups implies the inclusion for every group. -/
theorem dimension_five_le_gamma_four_of_finite
    (hfinite : ∀ (Q : Type u) [Group Q] [Finite Q],
      dimensionSubgroup Q 5 ≤ gamma Q 4) (G : Type u) [Group G] :
    dimensionSubgroup G 5 ≤ gamma G 4 := by
  letI := Tahara.gamma_normal (G := G) 4
  exact dimensionSubgroup_le_of_quotient_eq_bot _ 5
    (dimension_five_eq_bot_of_class_three_of_finite hfinite
      (G ⧸ gamma G 4) (gamma_quotient_eq_bot 4))

/-- The finitely generated class-three case of the main theorem. -/
theorem dimension_five_eq_bot_of_fg_class_three (G : Type u) [Group G] [Group.FG G]
    (h4 : gamma G 4 = ⊥) : dimensionSubgroup G 5 = ⊥ :=
  dimension_five_eq_bot_of_fg_class_three_of_finite
    dimension_five_le_gamma_four_finite G h4

/-- Every group of class at most three has trivial fifth dimension subgroup. -/
theorem dimension_five_eq_bot_of_class_three (G : Type u) [Group G]
    (h4 : gamma G 4 = ⊥) : dimensionSubgroup G 5 = ⊥ :=
  dimension_five_eq_bot_of_class_three_of_finite
    dimension_five_le_gamma_four_finite G h4

/-- For every group, the fifth integral dimension subgroup is contained
in the fourth term of the lower central series. -/
theorem dimension_five_le_gamma_four (G : Type u) [Group G] :
    dimensionSubgroup G 5 ≤ gamma G 4 :=
  dimension_five_le_gamma_four_of_finite dimension_five_le_gamma_four_finite G

/-- The unrestricted elementwise statement in Tahara's notation. -/
theorem tahara_D5_mem_gamma_four_all {G : Type u} [Group G] {g : G}
    (hg : Tahara.D5 G g) : g ∈ Tahara.gamma G 4 :=
  dimension_five_le_gamma_four G ((mem_dimension_five_iff g).mpr hg)

end GammaFour
