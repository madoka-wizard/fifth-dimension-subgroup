import GammaFour.TaharaBridge
import Mathlib.GroupTheory.PGroup

namespace GammaFour

variable {G : Type*} [Group G]

theorem orderedProduct_single {ι M : Type*} [Fintype ι] [LinearOrder ι] [Monoid M]
    (f : ι → M) (i : ι) (hf : ∀ j, j ≠ i → f j = 1) : Tahara.orderedProduct f = f i := by
  unfold Tahara.orderedProduct
  rw [List.prod_map_eq_pow_single i f (fun j hj _ => hf j hj)]
  have hc : (Finset.univ.sort (· ≤ ·)).count i = 1 :=
    List.count_eq_one_of_mem (Finset.sort_nodup _ _) (by simp)
  rw [hc, pow_one]

theorem coordinate_no_small_power (C : TaharaData G) (i : Fin C.s) (n : ℕ)
    (hn : n < C.d i) (hpos : 0 < n) : C.x i ^ n ∉ gamma G 2 := by
  classical
  intro hmem
  let z : (j : Fin C.s) → Fin (C.d j) := fun j => ⟨0, by have := C.d_ge_two j; omega⟩
  let a := Function.update z i (⟨n, hn⟩ : Fin (C.d i))
  have hz : Tahara.orderedProduct (fun j => C.x j ^ (z j).val) = 1 := by
    simp [z, Tahara.orderedProduct]
  have ha : Tahara.orderedProduct (fun j => C.x j ^ (a j).val) = C.x i ^ n := by
    rw [orderedProduct_single _ i]
    · simp [a]
    · intro j hj
      simp [a, Function.update_of_ne hj, z]
  obtain ⟨a₀, _, hu⟩ := C.x_coordinates 1
  have haz : a = z := by
    apply (hu a ?_).trans (hu z ?_).symm
    · change 1 * (Tahara.orderedProduct _)⁻¹ ∈ gamma G 2
      rw [ha, one_mul]
      exact (gamma G 2).inv_mem hmem
    · change 1 * (Tahara.orderedProduct _)⁻¹ ∈ gamma G 2
      rw [hz]
      simp
  have hh := congrArg (fun f => (f i).val) haz
  have : n = 0 := by simpa [a, z] using hh
  omega

theorem coordinate_quotient_order (C : TaharaData G) (i : Fin C.s) :
    letI : (gamma G 2).Normal := Tahara.gamma_normal 2
    orderOf (QuotientGroup.mk (C.x i) : G ⧸ gamma G 2) = C.d i := by
  letI : (gamma G 2).Normal := Tahara.gamma_normal 2
  apply (orderOf_eq_iff (by have := C.d_ge_two i; omega)).mpr
  constructor
  · change (QuotientGroup.mk' (gamma G 2)) (C.x i) ^ C.d i = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (C.x_power_mem i)
  · intro n hn hpos hh
    apply coordinate_no_small_power C i n hn hpos
    apply (QuotientGroup.eq_one_iff _).mp
    simpa only [map_pow] using hh

/-- The coordinate moduli are actual cyclic orders, hence prime powers. -/
theorem coordinate_d_prime_power {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (C : TaharaData G) (i : Fin C.s) : ∃ k : ℕ, C.d i = p ^ k := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : (gamma G 2).Normal := Tahara.gamma_normal 2
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp (hG.to_quotient (gamma G 2))
    (QuotientGroup.mk (C.x i))
  exact ⟨k, (coordinate_quotient_order C i).symm.trans hk⟩

end GammaFour
