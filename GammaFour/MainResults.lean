import GammaFour.General

/-!
# Main results

Compiled formulations of the statements advertised in the README. The
expanded statement fixes the meaning of the integral dimension subgroup.
-/

namespace GammaFour

/-- A check of the meaning of the final result with the project's aliases
expanded: no finiteness, nilpotence, or coordinate assumptions on `G`. -/
theorem dimension_five_expanded (G : Type*) [Group G] (g : G)
    (hg : (MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ G) - 1 ∈
      Submodule.span ℤ {r : MonoidAlgebra ℤ G | ∃ w : List G,
        w.length = 5 ∧
        (w.map (fun x => (MonoidAlgebra.single x (1 : ℤ) : MonoidAlgebra ℤ G) - 1)).prod = r}) :
    g ∈ lowerCentralSeries G 3 := by
  apply tahara_D5_mem_gamma_four_all
  simpa only [Tahara.D5, Tahara.AugPow, show ¬(5 : ℕ) = 0 by decide,
    if_false, Tahara.positiveAugPow, Tahara.deltaWord, Tahara.delta] using hg

end GammaFour

namespace GammaFour.MainResults

example (G : Type*) [Group G] : dimensionSubgroup G 5 ≤ gamma G 4 :=
  dimension_five_le_gamma_four G

example (G : Type*) [Group G] (h4 : gamma G 4 = ⊥) : dimensionSubgroup G 5 = ⊥ :=
  dimension_five_eq_bot_of_class_three G h4

example (G : Type*) [Group G] [Finite G] : dimensionSubgroup G 5 ≤ gamma G 4 :=
  dimension_five_le_gamma_four_finite G

example (G : Type*) [Group G] [Finite G] (C : Tahara.CyclicCoordinates G)
    (h5 : Tahara.gamma G 5 = ⊥) (g : G) :
    Tahara.D5 G g ↔ ∃ P : Tahara.Parameters C.s C.t,
      Tahara.AdmissibleExplicit C P ∧ Tahara.taharaWord C P = g :=
  Tahara.tahara_theorem C h5 g

example (G : Type*) [Group G] [Group.FG G] (hG : Group.IsNilpotent G)
    {g : G} (hg : g ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N :=
  FiniteApproximation.finite_normal_separator G hG hg

end GammaFour.MainResults
