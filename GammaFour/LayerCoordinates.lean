import GammaFour.CyclicDecomposition

namespace GammaFour

variable {G : Type*} [Group G]

theorem layer_quotient_commutative (H N : Subgroup G) [N.Normal]
    (hc : ∀ a b : H, paperComm (a : G) (b : G) ∈ N) :
    ∀ a b : H ⧸ N.comap H.subtype, a * b = b * a := by
  intro a b
  refine QuotientGroup.induction_on a (fun x => ?_)
  refine QuotientGroup.induction_on b (fun y => ?_)
  apply (Tahara.commR_eq_one_iff_commute.mp ?_).eq
  change paperComm ((QuotientGroup.mk' (N.comap H.subtype)) x)
    ((QuotientGroup.mk' (N.comap H.subtype)) y) = 1
  rw [← map_paperComm]
  exact (QuotientGroup.eq_one_iff (N := N.comap H.subtype) _).mpr (hc x y)

/-- Bounded coordinates for one quotient of subgroups, in the ambient group. -/
structure LayerCoordinates (H N : Subgroup G) where
  size : ℕ
  modulus : Fin size → ℕ
  ge_two : ∀ i, 2 ≤ modulus i
  dvd_of_le : ∀ {i j}, i ≤ j → modulus i ∣ modulus j
  generator : Fin size → H
  power_mem : ∀ i, (generator i : G) ^ modulus i ∈ N
  coordinates : ∀ g : H, ∃! a : (i : Fin size) → Fin (modulus i),
    Tahara.EqMod N (g : G) (Tahara.orderedProduct (fun i => (generator i : G) ^ (a i).val))

theorem layerCoordinates_nonempty [Finite G] (H N : Subgroup G) [N.Normal]
    (hcomm : ∀ a b : H ⧸ N.comap H.subtype, a * b = b * a)
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    Nonempty (LayerCoordinates H N) := by
  classical
  let Q := H ⧸ N.comap H.subtype
  letI : CommGroup Q := { inferInstanceAs (Group Q) with mul_comm := hcomm }
  let q : H →* Q := QuotientGroup.mk' (N.comap H.subtype)
  obtain ⟨D⟩ := cyclicDecomposition_nonempty hp
    ((hG.to_subgroup H).to_quotient (N.comap H.subtype))
  have lifts (i : Fin D.size) : ∃ x : H, q x = D.generator i :=
    QuotientGroup.mk'_surjective _ (D.generator i)
  choose x hx using lifts
  have word_map (a : D.Exponent) :
      q (Tahara.orderedProduct (fun i => x i ^ (a i).val)) =
        Tahara.orderedProduct (fun i => D.generator i ^ (a i).val) := by
    unfold Tahara.orderedProduct
    rw [map_list_prod, List.map_map]
    congr 2
    funext i
    simp only [Function.comp_apply, map_pow, hx]
  have equiv (g : H) (a : D.Exponent) :
      q g = Tahara.orderedProduct (fun i => D.generator i ^ (a i).val) ↔
        Tahara.EqMod N (g : G)
          (Tahara.orderedProduct (fun i => (x i : G) ^ (a i).val)) := by
    have hh := QuotientGroup.eq_one_iff (N := N.comap H.subtype)
      (g * (Tahara.orderedProduct (fun i => x i ^ (a i).val))⁻¹)
    change q (g * (Tahara.orderedProduct (fun i => x i ^ (a i).val))⁻¹) = 1 ↔
      (g * (Tahara.orderedProduct (fun i => x i ^ (a i).val))⁻¹) ∈ N.comap H.subtype at hh
    rw [map_mul, map_inv, word_map, mul_inv_eq_one] at hh
    simpa only [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul,
      Subgroup.coe_inv, Tahara.CyclicCoordinates.coe_orderedProduct_subgroup,
      Subgroup.coe_pow, Tahara.EqMod] using hh
  refine ⟨{
    size := D.size
    modulus := D.modulus
    ge_two := D.ge_two
    dvd_of_le := D.dvd_of_le
    generator := x
    power_mem := ?_
    coordinates := ?_
  }⟩
  · intro i
    have hh : q (x i ^ D.modulus i) = 1 := by rw [map_pow, hx, D.generator_pow]
    exact (QuotientGroup.eq_one_iff (N := N.comap H.subtype) _).mp hh
  · intro g
    obtain ⟨a, ha, hu⟩ := D.coordinates (q g)
    exact ⟨a, (equiv g a).mp ha, fun a' ha' => hu a' ((equiv g a').mpr ha')⟩

namespace LayerCoordinates

variable {H N : Subgroup G} (D : LayerCoordinates H N)

abbrev Exponent := (i : Fin D.size) → Fin (D.modulus i)

noncomputable def exponent (g : H) : D.Exponent := (D.coordinates g).choose

def natWord (a : D.Exponent) : G :=
  Tahara.orderedProduct (fun i => (D.generator i : G) ^ (a i).val)

theorem exponent_spec (g : H) : Tahara.EqMod N (g : G) (D.natWord (D.exponent g)) :=
  (D.coordinates g).choose_spec.1

theorem natWord_mem (a : D.Exponent) : D.natWord a ∈ H :=
  Tahara.orderedProduct_mem _ _ (fun i => H.pow_mem (D.generator i).property _)

theorem exponent_one : D.exponent 1 = fun i => ⟨0, by have := D.ge_two i; omega⟩ := by
  apply ((D.coordinates 1).choose_spec.2 _ ?_).symm
  simp [Tahara.EqMod, Tahara.orderedProduct]

end LayerCoordinates
end GammaFour
