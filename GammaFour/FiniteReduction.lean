import GammaFour.CentralSeries
import GammaFour.Functoriality

namespace GammaFour

universe u

/-- Reduction to groups of class at most three via the quotient by `gamma G 4`. -/
theorem dimension_five_le_gamma_four_of_classThree
    (h : ∀ (Q : Type u) [Group Q] [Finite Q],
      gamma Q 4 = ⊥ → dimensionSubgroup Q 5 = ⊥)
    (G : Type u) [Group G] [Finite G] :
    dimensionSubgroup G 5 ≤ gamma G 4 := by
  letI := Tahara.gamma_normal (G := G) 4
  exact dimensionSubgroup_le_of_quotient_eq_bot _ 5
    (h (G ⧸ gamma G 4) (gamma_quotient_eq_bot 4))

end GammaFour
