import GammaFour.ClassThree
import GammaFour.Dimension
import Tahara.Main

namespace GammaFour

variable {G : Type*} [Group G]

abbrev TaharaData := Tahara.CyclicCoordinates
abbrev TaharaParameters := Tahara.Parameters
abbrev Satisfies := @Tahara.AdmissibleExplicit
abbrev word := @Tahara.taharaWord

theorem eqMod_gamma_four_iff (h4 : gamma G 4 = ⊥) (a b : G) :
    Tahara.EqMod (gamma G 4) a b ↔ a = b := by
  change a * b⁻¹ ∈ gamma G 4 ↔ a = b
  rw [h4, Subgroup.mem_bot, mul_inv_eq_one]

theorem coordinate_x_power (h4 : gamma G 4 = ⊥) (C : TaharaData G) (i : Fin C.s) :
    C.x i ^ C.d i = Tahara.orderedProduct (fun k => C.y k ^ C.b i k) *
      Tahara.orderedProduct (fun l => C.z l ^ C.c i l) :=
  (eqMod_gamma_four_iff h4 _ _).mp (C.structure_x i)

theorem coordinate_y_power (h4 : gamma G 4 = ⊥) (C : TaharaData G) (k : Fin C.t) :
    C.y k ^ C.e k = Tahara.orderedProduct (fun l => C.z l ^ C.deltaCoeff k l) :=
  (eqMod_gamma_four_iff h4 _ _).mp (C.structure_y k)

theorem coordinate_z_power (h4 : gamma G 4 = ⊥) (C : TaharaData G) (l : Fin C.r) :
    C.z l ^ C.f l = 1 := by
  have h : C.z l ^ C.f l ∈ gamma G 4 := C.z_power_mem l
  rwa [h4, Subgroup.mem_bot] at h

theorem coordinate_comm_power (h4 : gamma G 4 = ⊥) (C : TaharaData G)
    (p : Tahara.StrictPair C.s) :
    paperComm (C.x p.i ^ C.d p.i) (C.x p.j) =
      Tahara.orderedProduct (fun l => C.z l ^ C.alpha p.i p.j l) :=
  (eqMod_gamma_four_iff h4 _ _).mp (C.structure_comm p)

def generatorSet (C : TaharaData G) : Set G :=
  {g | ∃ P : TaharaParameters C.s C.t, Satisfies C P ∧ word C P = g}

theorem tahara_description [Finite G] (h4 : gamma G 4 = ⊥) (C : TaharaData G) (g : G) :
    g ∈ dimensionSubgroup G 5 ↔ g ∈ generatorSet C := by
  exact Tahara.tahara_theorem C (classFour_of_classThree h4) g

theorem dimension_five_eq_generated [Finite G] (h4 : gamma G 4 = ⊥) (C : TaharaData G) :
    dimensionSubgroup G 5 = Subgroup.closure (generatorSet C) := by
  apply le_antisymm
  · intro g hg
    exact Subgroup.subset_closure ((tahara_description h4 C g).mp hg)
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    exact (tahara_description h4 C g).mpr hg

theorem dimension_five_eq_bot_of_words [Finite G] (h4 : gamma G 4 = ⊥)
    (C : TaharaData G)
    (hw : ∀ P : TaharaParameters C.s C.t, Satisfies C P → word C P = 1) :
    dimensionSubgroup G 5 = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  obtain ⟨P, hP, rfl⟩ := (tahara_description h4 C g).mp hg
  exact hw P hP

theorem word_second_block_eq_one (h4 : gamma G 4 = ⊥)
    (C : TaharaData G) (P : TaharaParameters C.s C.t) :
    Tahara.orderedProduct (fun q : Fin C.s ×ₗ Tahara.StrictPair C.t =>
      let q' := ofLex q
      paperComm (C.y q'.2.j) (C.y q'.2.i) ^ (C.b q'.1 q'.2.j * P.v q'.1 q'.2.i)) = 1 := by
  have hc (k l : Fin C.t) : paperComm (C.y l) (C.y k) = 1 :=
    Tahara.commR_eq_one_iff_commute.mpr (gamma2_commutative h4 (C.y_mem l) (C.y_mem k))
  simp [hc, Tahara.orderedProduct]

theorem word_third_block_eq_one (h4 : gamma G 4 = ⊥)
    (C : TaharaData G) (P : TaharaParameters C.s C.t) :
    Tahara.orderedProduct (fun q : Tahara.WeakTriple C.s =>
      triple (C.x q.i ^ C.d q.i) (C.x q.j) (C.x q.k) ^ P.w q) = 1 := by
  have hc (q : Tahara.WeakTriple C.s) :
      triple (C.x q.i ^ C.d q.i) (C.x q.j) (C.x q.k) = 1 :=
    triple_eq_one_of_first_mem_gamma2 h4 (C.x_power_mem q.i) _ _
  simp [hc, Tahara.orderedProduct]

/-- Formula (2.6): the parameters `w` remain unchanged. -/
theorem word_eq_first_block (h4 : gamma G 4 = ⊥)
    (C : TaharaData G) (P : TaharaParameters C.s C.t) :
    word C P = Tahara.orderedProduct (fun p : Tahara.StrictPair C.s =>
      paperComm (C.x p.i ^ (P.u p * (C.d p.j : ℤ))) (C.x p.j)) := by
  change _ * _ * _ = _
  rw [word_second_block_eq_one h4 C P, word_third_block_eq_one h4 C P,
    mul_one, mul_one]

end GammaFour
