import GammaFour.SylowReduction
import GammaFour.CoordinateExistence
import GammaFour.WordVanishing

namespace GammaFour

universe u

theorem dimension_five_eq_bot_of_primary {G : Type u} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (h4 : gamma G 4 = ⊥) :
    dimensionSubgroup G 5 = ⊥ := by
  obtain ⟨C⟩ := finite_pGroup_coordinates hp hG h4
  exact dimension_five_eq_bot_of_words h4 C (admissible_word_eq_one hp hG h4 C)

/-- For every finite group, the fifth integral dimension subgroup is
contained in the fourth term of the lower central series. -/
theorem dimension_five_le_gamma_four_finite (G : Type u) [Group G] [Finite G] :
    dimensionSubgroup G 5 ≤ gamma G 4 := by
  apply dimension_five_le_gamma_four_of_pGroup _ G
  intro p hp Q _ _ hP h4
  exact dimension_five_eq_bot_of_primary hp hP h4

/-- The elementwise inclusion in Tahara's notation. -/
theorem tahara_D5_mem_gamma_four {G : Type u} [Group G] [Finite G] {g : G}
    (hg : Tahara.D5 G g) : g ∈ Tahara.gamma G 4 :=
  dimension_five_le_gamma_four_finite G ((mem_dimension_five_iff g).mpr hg)

end GammaFour
