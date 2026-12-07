import GammaFour.LayerCoordinates

namespace GammaFour

variable {G : Type*} [Group G]

/-- Assemble the three quotient decompositions and derive every structure
coefficient from bounded coordinates of an actual group element. -/
noncomputable def cyclicCoordinates_of_layers (h4 : gamma G 4 = ⊥)
    (X : LayerCoordinates (⊤ : Subgroup G) (gamma G 2))
    (Y : LayerCoordinates (gamma G 2) (gamma G 3))
    (Z : LayerCoordinates (gamma G 3) (gamma G 4)) : TaharaData G := by
  let xp (i : Fin X.size) : gamma G 2 := ⟨(X.generator i : G) ^ X.modulus i, X.power_mem i⟩
  let b (i : Fin X.size) := Y.exponent (xp i)
  let residual (i : Fin X.size) : gamma G 3 :=
    ⟨(xp i : G) * (Y.natWord (b i))⁻¹, Y.exponent_spec (xp i)⟩
  let c (i : Fin X.size) := Z.exponent (residual i)
  let yp (k : Fin Y.size) : gamma G 3 :=
    ⟨(Y.generator k : G) ^ Y.modulus k, Y.power_mem k⟩
  let delta (k : Fin Y.size) := Z.exponent (yp k)
  let cp (i j : Fin X.size) : gamma G 3 :=
    ⟨paperComm (xp i) (X.generator j), comm_gamma2_mem_gamma3 (xp i).property _⟩
  let alpha (i j : Fin X.size) := Z.exponent (cp i j)
  have cz (g : gamma G 3) : (g : G) = Z.natWord (Z.exponent g) :=
    (eqMod_gamma_four_iff h4 _ _).mp (Z.exponent_spec g)
  have cx (i : Fin X.size) : (xp i : G) = Y.natWord (b i) * Z.natWord (c i) := by
    have hh := cz (residual i)
    calc
      (xp i : G) = ((xp i : G) * (Y.natWord (b i))⁻¹) * Y.natWord (b i) := by group
      _ = Z.natWord (c i) * Y.natWord (b i) := by rw [← hh]
      _ = Y.natWord (b i) * Z.natWord (c i) :=
        (gamma3_commutes h4 (Z.natWord_mem (c i)) _).eq
  exact {
    s := X.size
    t := Y.size
    r := Z.size
    x := fun i => X.generator i
    y := fun k => Y.generator k
    z := fun l => Z.generator l
    d := X.modulus
    e := Y.modulus
    f := Z.modulus
    d_ge_two := X.ge_two
    e_ge_two := Y.ge_two
    f_ge_two := Z.ge_two
    d_dvd_of_le := X.dvd_of_le
    e_dvd_of_le := Y.dvd_of_le
    f_dvd_of_le := Z.dvd_of_le
    y_mem := fun k => (Y.generator k).property
    z_mem := fun l => (Z.generator l).property
    x_power_mem := X.power_mem
    y_power_mem := Y.power_mem
    z_power_mem := Z.power_mem
    x_coordinates := fun g => X.coordinates ⟨g, Subgroup.mem_top g⟩
    y_coordinates := Y.coordinates
    z_coordinates := Z.coordinates
    b := fun i k => ((b i k).val : ℤ)
    c := fun i l => ((c i l).val : ℤ)
    deltaCoeff := fun k l => ((delta k l).val : ℤ)
    alpha := fun i j l => ((alpha i j l).val : ℤ)
    b_nonneg := fun _ _ => Int.natCast_nonneg _
    b_lt := fun i k => by exact_mod_cast (b i k).isLt
    c_nonneg := fun _ _ => Int.natCast_nonneg _
    c_lt := fun i l => by exact_mod_cast (c i l).isLt
    delta_nonneg := fun _ _ => Int.natCast_nonneg _
    delta_lt := fun k l => by exact_mod_cast (delta k l).isLt
    alpha_nonneg := fun _ _ _ => Int.natCast_nonneg _
    alpha_lt := fun i j l => by exact_mod_cast (alpha i j l).isLt
    alpha_diag := by
      intro i l
      have hh : cp i i = 1 := by
        apply Subtype.ext
        exact Tahara.commR_eq_one_iff_commute.mpr ((Commute.refl (X.generator i : G)).pow_left _)
      simp [alpha, hh, Z.exponent_one]
    structure_x := by
      intro i
      apply (eqMod_gamma_four_iff h4 _ _).mpr
      simpa only [zpow_natCast] using cx i
    structure_y := by
      intro k
      apply (eqMod_gamma_four_iff h4 _ _).mpr
      simpa only [zpow_natCast] using cz (yp k)
    structure_comm := by
      intro pair
      apply (eqMod_gamma_four_iff h4 _ _).mpr
      simpa only [zpow_natCast] using cz (cp pair.i pair.j)
  }

/-- Existence of all the data assumed by the original Tahara theorem. -/
theorem finite_pGroup_coordinates [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (h4 : gamma G 4 = ⊥) : Nonempty (TaharaData G) := by
  letI := Tahara.gamma_normal (G := G) 2
  letI := Tahara.gamma_normal (G := G) 3
  letI := Tahara.gamma_normal (G := G) 4
  obtain ⟨X⟩ := layerCoordinates_nonempty (⊤ : Subgroup G) (gamma G 2)
    (layer_quotient_commutative _ _ (fun a b => comm_mem_gamma_two (a : G) (b : G))) hp hG
  obtain ⟨Y⟩ := layerCoordinates_nonempty (gamma G 2) (gamma G 3)
    (layer_quotient_commutative _ _ (fun a b => by
      change Tahara.commR (a : G) (b : G) ∈ gamma G 3
      rw [Tahara.commR_eq_one_iff_commute.mpr (gamma2_commutative h4 a.property b.property)]
      exact (gamma G 3).one_mem)) hp hG
  obtain ⟨Z⟩ := layerCoordinates_nonempty (gamma G 3) (gamma G 4)
    (layer_quotient_commutative _ _ (fun a b => by
      rw [gamma3_central h4 a.property]
      exact (gamma G 4).one_mem)) hp hG
  exact ⟨cyclicCoordinates_of_layers h4 X Y Z⟩

end GammaFour
