import GammaFour.Conventions

namespace GammaFour

noncomputable section

/-- The actual integral dimension subgroup, including `D₀ = G`.
For positive degrees this is definitionally Tahara's subgroup. -/
def dimensionSubgroup (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  if hn : 1 ≤ n then Tahara.dimensionSubgroup G n hn else ⊤

theorem mem_dimensionSubgroup_iff {G : Type*} [Group G] (n : ℕ) (g : G) :
    g ∈ dimensionSubgroup G n ↔ Tahara.delta G g ∈ Tahara.AugPow G n := by
  by_cases hn : 1 ≤ n
  · rw [dimensionSubgroup, dif_pos hn]
    rfl
  · have : n = 0 := by omega
    subst n
    simp [dimensionSubgroup, Tahara.AugPow]

theorem mem_dimension_five_iff {G : Type*} [Group G] (g : G) :
    g ∈ dimensionSubgroup G 5 ↔ Tahara.D5 G g :=
  mem_dimensionSubgroup_iff 5 g

end
end GammaFour
