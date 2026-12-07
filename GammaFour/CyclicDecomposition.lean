import GammaFour.TaharaBridge
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fin.Tuple.Sort

namespace GammaFour

/-- Nontrivial cyclic factors, ordered by divisibility. -/
structure CyclicDecomposition (A : Type*) [Group A] where
  size : ℕ
  modulus : Fin size → ℕ
  ge_two : ∀ i, 2 ≤ modulus i
  dvd_of_le : ∀ {i j}, i ≤ j → modulus i ∣ modulus j
  equiv : A ≃* ((i : Fin size) → Multiplicative (ZMod (modulus i)))

theorem cyclicDecomposition_nonempty {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) : Nonempty (CyclicDecomposition A) := by
  classical
  obtain ⟨ι, fι, m, hm, ⟨E⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  letI : Fintype ι := fι
  let e := Fintype.equivFin ι
  let n : Fin (Fintype.card ι) → ℕ := fun i => m (e.symm i)
  let F := E.trans (Tahara.piReindexMulEquiv (fun i => Multiplicative (ZMod (m i))) e)
  have hn (i : Fin (Fintype.card ι)) : 1 < n i := hm (e.symm i)
  have powers (i : Fin (Fintype.card ι)) : ∃ k : ℕ, n i = p ^ k := by
    let g : A := F.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
    obtain ⟨k, hk⟩ := hA g
    have hcoord := congrArg (fun x => Multiplicative.toAdd (F x i)) hk
    have hz : ((p ^ k : ℕ) : ZMod (n i)) = 0 := by
      simpa [g, map_pow] using hcoord
    have hdiv : n i ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp hz
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hdiv
    exact ⟨a, ha⟩
  choose k hk using powers
  let σ := Tuple.sort k
  let R := Tahara.piReindexMulEquiv
    (fun i => Multiplicative (ZMod (n i))) σ.symm
  refine ⟨{
    size := Fintype.card ι
    modulus := fun i => n (σ i)
    ge_two := fun i => hn (σ i)
    dvd_of_le := ?_
    equiv := F.trans R
  }⟩
  intro i j hij
  rw [hk, hk]
  exact pow_dvd_pow p (Tuple.monotone_sort k hij)

namespace CyclicDecomposition

variable {A : Type*} [Group A] (D : CyclicDecomposition A)

abbrev Exponent := (i : Fin D.size) → Fin (D.modulus i)

noncomputable def exponentEquiv : D.Exponent ≃
    ((i : Fin D.size) → Multiplicative (ZMod (D.modulus i))) := by
  letI (i : Fin D.size) : NeZero (D.modulus i) := ⟨by have := D.ge_two i; omega⟩
  exact Equiv.piCongrRight fun i =>
    (ZMod.finEquiv (D.modulus i)).toEquiv.trans Multiplicative.ofAdd

noncomputable def generator (i : Fin D.size) : A :=
  D.equiv.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))

theorem generator_pow (i : Fin D.size) : D.generator i ^ D.modulus i = 1 := by
  apply D.equiv.injective
  rw [map_pow, generator, D.equiv.apply_symm_apply, ← Pi.mulSingle_pow, D.equiv.map_one]
  have hh : (Multiplicative.ofAdd (1 : ZMod (D.modulus i))) ^ D.modulus i = 1 := by
    change Multiplicative.ofAdd ((D.modulus i) • (1 : ZMod (D.modulus i))) = 1
    simp
  rw [hh, Pi.mulSingle_one]

theorem equiv_generator_pow (a : D.Exponent) (i : Fin D.size) :
    D.equiv (D.generator i ^ (a i).val) = Pi.mulSingle i ((D.exponentEquiv a) i) := by
  letI (j : Fin D.size) : NeZero (D.modulus j) := ⟨by have := D.ge_two j; omega⟩
  rw [map_pow, generator, D.equiv.apply_symm_apply, ← Pi.mulSingle_pow]
  congr 1
  change Multiplicative.ofAdd 1 ^ (a i).val =
    Multiplicative.ofAdd (ZMod.finEquiv (D.modulus i) (a i))
  rw [← ofAdd_nsmul]
  apply congrArg Multiplicative.ofAdd
  rw [Tahara.GammaFourCoordinates.zmod_finEquiv_apply_eq_natCast]
  simp

theorem equiv_word (a : D.Exponent) :
    D.equiv (Tahara.orderedProduct (fun i => D.generator i ^ (a i).val)) =
      D.exponentEquiv a := by
  unfold Tahara.orderedProduct
  rw [map_list_prod, List.map_map]
  change Tahara.orderedProduct (fun i => D.equiv (D.generator i ^ (a i).val)) = _
  simp_rw [D.equiv_generator_pow]
  rw [Tahara.orderedProduct_eq_finset_prod, Finset.univ_prod_mulSingle]

theorem coordinates (g : A) : ∃! a : D.Exponent,
    g = Tahara.orderedProduct (fun i => D.generator i ^ (a i).val) := by
  refine ⟨D.exponentEquiv.symm (D.equiv g), ?_, ?_⟩
  · apply D.equiv.injective
    rw [D.equiv_word, D.exponentEquiv.apply_symm_apply]
  · intro a ha
    apply D.exponentEquiv.injective
    rw [D.exponentEquiv.apply_symm_apply, ha, D.equiv_word]

end CyclicDecomposition
end GammaFour
