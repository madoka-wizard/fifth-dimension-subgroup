import GammaFour.FiniteReduction

namespace GammaFour

universe u

/-- A finite nilpotent group is the direct product of its Sylow subgroups. -/
theorem finite_nilpotent_sylow_coordinates (Q : Type u) [Group Q] [Finite Q]
    (h4 : gamma Q 4 = ⊥) :
    Nonempty ((∀ p : (Nat.card Q).primeFactors, ∀ P : Sylow p Q, P) ≃* Q) := by
  exact (isNilpotent_of_finite_tfae.out 0 4).mp (classThree_isNilpotent h4)

theorem sylow_projections_separate (Q : Type u) [Group Q] [Finite Q]
    (E : (∀ p : (Nat.card Q).primeFactors, ∀ P : Sylow p Q, P) ≃* Q)
    (g : Q) (hg : ∀ p P, E.symm g p P = 1) : g = 1 := by
  apply E.symm.injective
  ext p P
  simpa using hg p P

/-- For a finite group of class at most three, triviality of `D₅` passes up
from the Sylow subgroups. -/
theorem dimension_five_eq_bot_of_pGroup
    (hP : ∀ (p : ℕ) (_ : p.Prime) (P : Type u) [Group P] [Finite P],
      IsPGroup p P → gamma P 4 = ⊥ → dimensionSubgroup P 5 = ⊥)
    (Q : Type u) [Group Q] [Finite Q] (h4 : gamma Q 4 = ⊥) :
    dimensionSubgroup Q 5 = ⊥ := by
  obtain ⟨E⟩ := finite_nilpotent_sylow_coordinates Q h4
  apply le_antisymm _ bot_le
  intro g hg
  apply sylow_projections_separate Q E g
  intro p P
  let projection : Q →* P :=
    { toFun := fun g => E.symm g p P
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have hm := map_mem_dimensionSubgroup projection 5 hg
  rw [hP p (Nat.prime_of_mem_primeFactors p.property) P P.isPGroup'
    (classThree_subgroup h4 (P : Subgroup Q)), Subgroup.mem_bot] at hm
  exact hm

/-- The inclusion for finite groups reduces to finite p-groups of class at most three. -/
theorem dimension_five_le_gamma_four_of_pGroup
    (hP : ∀ (p : ℕ) (_ : p.Prime) (P : Type u) [Group P] [Finite P],
      IsPGroup p P → gamma P 4 = ⊥ → dimensionSubgroup P 5 = ⊥)
    (G : Type u) [Group G] [Finite G] :
    dimensionSubgroup G 5 ≤ gamma G 4 :=
  dimension_five_le_gamma_four_of_classThree (dimension_five_eq_bot_of_pGroup hP) G

end GammaFour
