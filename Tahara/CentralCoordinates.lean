import Tahara.NormalForm
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Finite coordinates for the fourth lower-central layer

For a finite group of class at most four, `gamma G 4` is central and hence a
finite abelian group.  Mathlib's structure theorem therefore supplies a
finite product of nontrivial cyclic groups.  This file reindexes that product
by `Fin q`, converts the `ZMod` coordinates to genuinely bounded `Fin`
exponents, and splices them into the normal form from `Tahara.NormalForm`.

No cyclic decomposition is added to `TheoremStatement`: its existence is
derived from finiteness and `gamma G 5 = bottom`.
-/

namespace Tahara

universe u

variable {G : Type u} [Group G]

/-- Reindex a dependent product of monoids along an equivalence. -/
def piReindexMulEquiv {ι κ : Type*} (M : ι → Type*) [∀ i, Mul (M i)]
    (e : ι ≃ κ) :
    ((i : ι) → M i) ≃* ((j : κ) → M (e.symm j)) :=
  { Equiv.piCongrLeft' M e with
    map_mul' := fun _ _ => rfl }

/-- A finite cyclic decomposition of the actual subgroup `gamma G 4`.
The moduli are nontrivial and the index is the canonical ordered type
`Fin q`, which is convenient for the later collector. -/
structure GammaFourCoordinates (G : Type u) [Group G] where
  q : ℕ
  modulus : Fin q → ℕ
  modulus_gt_one : ∀ i, 1 < modulus i
  equiv : gamma G 4 ≃* ((i : Fin q) → Multiplicative (ZMod (modulus i)))

/-- The finite-abelian-group theorem applied to the central fourth layer. -/
theorem gammaFourCoordinates_nonempty [Finite G]
    (hclass : gamma G 5 = ⊥) : Nonempty (GammaFourCoordinates G) := by
  letI : CommGroup (gamma G 4) := gamma4CommGroup hclass
  obtain ⟨ι, fι, n, hn, ⟨E⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite (gamma G 4)
  letI : Fintype ι := fι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let reindex :
      ((i : ι) → Multiplicative (ZMod (n i))) ≃*
        ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (n (e.symm j)))) :=
    piReindexMulEquiv (fun i => Multiplicative (ZMod (n i))) e
  exact ⟨{
    q := Fintype.card ι
    modulus := fun j => n (e.symm j)
    modulus_gt_one := fun j => hn (e.symm j)
    equiv := E.trans reindex
  }⟩

/-- A fixed choice of fourth-layer cyclic coordinates. -/
noncomputable def chooseGammaFourCoordinates [Finite G]
    (hclass : gamma G 5 = ⊥) : GammaFourCoordinates G :=
  Classical.choice (gammaFourCoordinates_nonempty hclass)

namespace GammaFourCoordinates

variable (D : GammaFourCoordinates G)

theorem zmod_finEquiv_apply_eq_natCast {n : ℕ} [NeZero n] (a : Fin n) :
    ZMod.finEquiv n a = (a.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change (a : ZMod (n + 1)) = (a.val : ZMod (n + 1))
      exact (ZMod.natCast_zmod_val (n := n + 1) (a : ZMod (n + 1))).symm

/-- The decomposition itself transports commutativity back to `gamma G 4`.
This version does not need the class-four hypothesis as an argument because
that hypothesis was already used when constructing `D`. -/
def commGroup : CommGroup (gamma G 4) :=
  { inferInstanceAs (Group (gamma G 4)) with
    mul_comm := fun a b => by
      apply D.equiv.injective
      simp [mul_comm] }

/-- Canonical bounded exponents for the cyclic fourth-layer factors. -/
abbrev Exponent := (i : Fin D.q) → Fin (D.modulus i)

/-- Convert bounded representatives into the corresponding `ZMod`
coordinates. -/
noncomputable def exponentEquiv :
    Exponent D ≃ ((i : Fin D.q) → Multiplicative (ZMod (D.modulus i))) := by
  letI (i : Fin D.q) : NeZero (D.modulus i) :=
    ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (D.modulus_gt_one i))⟩
  exact Equiv.piCongrRight fun i =>
    (ZMod.finEquiv (D.modulus i)).toEquiv.trans Multiplicative.ofAdd

/-- Evaluate bounded central exponents in `gamma G 4`. -/
noncomputable def eval (a : Exponent D) : gamma G 4 :=
  D.equiv.symm (exponentEquiv D a)

/-- Read the unique bounded exponents of an element of `gamma G 4`. -/
noncomputable def coordinates (g : gamma G 4) : Exponent D :=
  (exponentEquiv D).symm (D.equiv g)

@[simp]
theorem eval_coordinates (g : gamma G 4) :
    eval D (coordinates D g) = g := by
  simp [eval, coordinates]

@[simp]
theorem coordinates_eval (a : Exponent D) :
    coordinates D (eval D a) = a := by
  simp [eval, coordinates]

/-- The bounded exponent map is an exact equivalence, not merely a choice of
representatives. -/
noncomputable def boundedEquiv : Exponent D ≃ gamma G 4 where
  toFun := eval D
  invFun := coordinates D
  left_inv := coordinates_eval D
  right_inv := eval_coordinates D

/-- The distinguished generator of one cyclic central coordinate. -/
noncomputable def generator (i : Fin D.q) : gamma G 4 :=
  D.equiv.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))

/-- The central word written as an ordered product of the distinguished
generators.  A `Finset` product is legitimate here because the factors are
in the commutative group transported from the cyclic decomposition. -/
noncomputable def generatorWord (a : Exponent D) : gamma G 4 := by
  letI : CommGroup (gamma G 4) := D.commGroup
  exact ∏ i, D.generator i ^ (a i).val

theorem equiv_generator_pow (a : Exponent D) (i : Fin D.q) :
    D.equiv (D.generator i ^ (a i).val) =
      Pi.mulSingle i ((D.exponentEquiv a) i) := by
  letI (j : Fin D.q) : NeZero (D.modulus j) :=
    ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (D.modulus_gt_one j))⟩
  rw [map_pow, generator, D.equiv.apply_symm_apply, ← Pi.mulSingle_pow]
  congr 1
  change Multiplicative.ofAdd 1 ^ (a i).val =
    Multiplicative.ofAdd (ZMod.finEquiv (D.modulus i) (a i))
  rw [← ofAdd_nsmul]
  apply congrArg Multiplicative.ofAdd
  rw [zmod_finEquiv_apply_eq_natCast]
  simp

/-- The abstract cyclic-coordinate evaluation is exactly the finite product
of powers of the fixed central generators. -/
theorem generatorWord_eq_eval (a : Exponent D) :
    generatorWord D a = eval D a := by
  letI : CommGroup (gamma G 4) := D.commGroup
  apply D.equiv.injective
  change D.equiv (∏ i, D.generator i ^ (a i).val) = D.equiv (D.eval a)
  rw [map_prod]
  simp_rw [equiv_generator_pow D a]
  rw [Finset.univ_prod_mulSingle]
  simp [eval]

end GammaFourCoordinates

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

/-- Every coordinate, including the central tail, is now bounded. -/
@[ext]
structure FullyBoundedCoordinates where
  xExp : XExponent C
  yExp : YExponent C
  zExp : ZExponent C
  centralExp : D.Exponent

noncomputable instance : DecidableEq (FullyBoundedCoordinates C D) :=
  Classical.decEq _

/-- A product presentation used to obtain the finite instance without
asking the deriving mechanism to synthesize a dependent `Fintype`. -/
def fullyBoundedProductEquiv :
    (XExponent C × YExponent C × ZExponent C × D.Exponent) ≃
      FullyBoundedCoordinates C D where
  toFun a := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2⟩
  invFun a := (a.xExp, a.yExp, a.zExp, a.centralExp)
  left_inv a := by rcases a with ⟨x, y, z, c⟩; rfl
  right_inv a := by cases a; rfl

noncomputable instance : Fintype (FullyBoundedCoordinates C D) :=
  Fintype.ofEquiv
    (XExponent C × YExponent C × ZExponent C × D.Exponent)
    (fullyBoundedProductEquiv C D)

/-- Replace the bounded fourth-layer exponents by the corresponding exact
element of `gamma G 4`. -/
noncomputable def fullyBoundedToNormal :
    FullyBoundedCoordinates C D ≃ NormalCoordinates C where
  toFun a := {
    xExp := a.xExp
    yExp := a.yExp
    zExp := a.zExp
    central := D.eval a.centralExp
  }
  invFun a := {
    xExp := a.xExp
    yExp := a.yExp
    zExp := a.zExp
    centralExp := D.coordinates a.central
  }
  left_inv a := by
    ext <;> simp
  right_inv a := by
    ext <;> simp

/-- D1 with the central tail decomposed as well: a finite product of bounded
cyclic exponent sets is genuinely equivalent to `G`. -/
noncomputable def fullyBoundedNormalFormEquiv :
    FullyBoundedCoordinates C D ≃ G :=
  (fullyBoundedToNormal C D).trans (normalFormEquiv C)

/-- The fully bounded normal form in the weight-increasing order
`X * Y * Z * gamma4` used by the integral basic-product basis. -/
noncomputable def fullyBoundedForwardNormalFormEquiv :
    FullyBoundedCoordinates C D ≃ G :=
  (fullyBoundedToNormal C D).trans (forwardNormalFormEquiv C)

/-- Under precisely the assumptions of `TheoremStatement`, suitable bounded
central coordinates and hence a fully bounded normal form exist. -/
theorem fullyBoundedNormalForm_nonempty [Finite G]
    (hclass : gamma G 5 = ⊥) :
    ∃ D : GammaFourCoordinates G,
      Nonempty (FullyBoundedCoordinates C D ≃ G) := by
  let D := chooseGammaFourCoordinates hclass
  exact ⟨D, ⟨fullyBoundedForwardNormalFormEquiv C D⟩⟩

end CyclicCoordinates

end Tahara
