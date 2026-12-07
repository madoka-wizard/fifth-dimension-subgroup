import Tahara.Coordinates
import Tahara.GroupCalculus
import Tahara.NormalForm

/-!
# Tahara's seven relation families

The definitions in this file are independent of the augmentation quotient.
`relationSubmodule` is the range of one explicit finite linear-combination
map, which makes coefficient extraction available without a choice from a
submodule span.
-/

namespace Tahara

variable {G : Type*} [Group G]

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

open CoordinateModule

/-- Sort two indices into the weakly ordered pair used by the cyclic
coordinate blocks. -/
noncomputable def sortedWeakPair {n : ℕ} (i j : Fin n) : WeakPair n :=
  if h : i ≤ j then WeakPair.mk i j h else WeakPair.mk j i (le_of_not_ge h)

@[simp]
theorem sortedWeakPair_of_le {n : ℕ} (i j : Fin n) (h : i ≤ j) :
    sortedWeakPair i j = WeakPair.mk i j h := by
  simp [sortedWeakPair, h]

@[simp]
theorem sortedWeakPair_of_lt {n : ℕ} (i j : Fin n) (h : j < i) :
    sortedWeakPair i j = WeakPair.mk j i h.le := by
  simp [sortedWeakPair, not_le.mpr h]

/-- The actual central commutator `κ_lk = [y_l,y_k]`, indexed by `k<l`. -/
def yyCommutator (p : StrictPair C.t) : gamma G 4 := by
  refine ⟨commR (C.y p.j) (C.y p.i), ?_⟩
  apply gamma_commutator_le (G := G) 2 2 (by omega) (by omega)
  exact commR_mem_commutator (C.y_mem p.j) (C.y_mem p.i)

/-- The actual central triple commutator `τ_ijk`. -/
def triplePowerCommutator (q : WeakTriple C.s) : gamma G 4 := by
  have hfirst : commR (C.x q.i ^ C.d q.i) (C.x q.j) ∈ gamma G 3 := by
    apply gamma_commutator_le (G := G) 2 1 (by omega) (by omega)
    exact commR_mem_commutator (C.x_power_mem q.i) (Subgroup.mem_top _)
  refine ⟨commR (commR (C.x q.i ^ C.d q.i) (C.x q.j)) (C.x q.k), ?_⟩
  apply gamma_commutator_le (G := G) 3 1 (by omega) (by omega)
  exact commR_mem_commutator hfirst (Subgroup.mem_top _)

/-! Linear abbreviations from (11.2). -/

noncomputable def Bmixed (i j : Fin C.s) : CoordinateModule C D :=
  ∑ k, C.b i k • mixedUnit C D j k

noncomputable def Bxxy (i : Fin C.s) (p : WeakPair C.s) :
    CoordinateModule C D :=
  ∑ k, C.b i k • xxyUnit C D p k

noncomputable def Cxz (i j : Fin C.s) : CoordinateModule C D :=
  ∑ l, C.c i l • xzUnit C D j l

noncomputable def DeltaXZ (k : Fin C.t) (i : Fin C.s) :
    CoordinateModule C D :=
  ∑ l, C.deltaCoeff k l • xzUnit C D i l

noncomputable def alphaFreeZ (i j : Fin C.s) : CoordinateModule C D :=
  ∑ l, C.alpha i j l • freeZUnit C D l

noncomputable def alphaXZ (i j a : Fin C.s) : CoordinateModule C D :=
  ∑ l, C.alpha i j l • xzUnit C D a l

noncomputable def Byy (i : Fin C.s) (k : Fin C.t) :
    CoordinateModule C D :=
  ∑ l, C.b i l • yyUnit C D (sortedWeakPair k l)

noncomputable def centralK (i : Fin C.s) (k : Fin C.t) :
    CoordinateModule C D :=
  ∑ l, if h : k < l then
    C.b i l • centralElement C D
      (yyCommutator C (StrictPair.mk k l h))
  else 0

/-- The coordinate representative `F_ij` of the retained integral basis
vector `d_i X_i X_j` (formula (13.4)).  The diagonal case has no
commutator correction. -/
noncomputable def scaledQuadraticCoordinate (p : WeakPair C.s) :
    CoordinateModule C D := by
  classical
  let i := p.i
  let j := p.j
  exact -(binomZ (C.d i) 2) •
      cubicUnit C D (WeakTriple.mk i i j le_rfl p.2) -
    binomZ (C.d i) 3 •
      quarticUnit C D (WeakQuadruple.iiij i j p.2) +
    Bmixed C D i j + Cxz C D i j +
    (if h : i < j then
      alphaFreeZ C D i j + alphaXZ C D i j j +
        centralElement C D (commPowerRemainder C (StrictPair.mk i j h))
    else 0)

/-! The seven relation families (12.1)--(12.7). -/

noncomputable def relationI (l : Fin C.r) : CoordinateModule C D :=
  (C.f l : ℤ) • freeZUnit C D l -
    centralElement C D (zPowerRemainder C l)

noncomputable def relationII (p : StrictPair C.s) : CoordinateModule C D :=
  let i := p.i
  let j := p.j
  let r : ℤ := C.dRatio i j
  (r * binomZ (C.d i) 2) •
      cubicUnit C D (WeakTriple.iij i j p.2) -
    binomZ (C.d j) 2 •
      cubicUnit C D (WeakTriple.ijj i j p.2) +
    Bmixed C D j i - r • Bmixed C D i j -
    r • alphaFreeZ C D i j +
    (r * binomZ (C.d i) 3) •
      quarticUnit C D (WeakQuadruple.iiij i j p.2.le) -
    binomZ (C.d j) 3 •
      quarticUnit C D (WeakQuadruple.ijjj i j p.2.le) -
    r • alphaXZ C D i j j +
    Cxz C D j i - r • Cxz C D i j -
    r • centralElement C D (commPowerRemainder C p)

/-- Relation II is the difference between the right-normal expansion of
`X_i (x_j^d_j - 1)` and `d_j/d_i` copies of `F_ij`. -/
theorem relationII_eq_alternate_sub_scaledQuadraticCoordinate
    (p : StrictPair C.s) :
    relationII C D p =
      (-binomZ (C.d p.j) 2) •
          cubicUnit C D (WeakTriple.ijj p.i p.j p.2) -
        binomZ (C.d p.j) 3 •
          quarticUnit C D (WeakQuadruple.ijjj p.i p.j p.2.le) +
        Bmixed C D p.j p.i + Cxz C D p.j p.i -
        (C.dRatio p.i p.j : ℤ) •
          scaledQuadraticCoordinate C D
            (WeakPair.mk p.i p.j p.2.le) := by
  classical
  have hp : p.i < p.j := p.2
  unfold relationII scaledQuadraticCoordinate
  simp only [WeakPair.i, WeakPair.j, WeakPair.mk, WeakTriple.iij,
    WeakTriple.mk, WeakQuadruple.iiij, WeakQuadruple.mk]
  split
  next h =>
    have hpair : StrictPair.mk p.i p.j h = p := by
      apply Subtype.ext
      rfl
    rw [hpair]
    module
  next h => exact (h hp).elim

noncomputable def relationIII (i : Fin C.s) (k : Fin C.t) :
    CoordinateModule C D :=
  (C.d i : ℤ) • mixedUnit C D i k +
    binomZ (C.d i) 2 • xxyUnit C D (WeakPair.ii i) k -
    Byy C D i k - centralK C D i k

noncomputable def relationIV (i : Fin C.s) (k : Fin C.t) :
    CoordinateModule C D :=
  (C.e k : ℤ) • mixedUnit C D i k - DeltaXZ C D k i

noncomputable def relationV (q : WeakTriple C.s) : CoordinateModule C D :=
  (C.d q.i : ℤ) • cubicUnit C D q +
    binomZ (C.d q.i) 2 • quarticUnit C D
      (WeakQuadruple.iijk q.i q.j q.k q.2.1 q.2.2) -
    Bxxy C D q.i (WeakPair.mk q.j q.k q.2.2) -
    alphaXZ C D q.i q.k q.j -
    alphaXZ C D q.i q.j q.k -
    centralElement C D (triplePowerCommutator C q)

noncomputable def relationVI (q : PrimeTriple C.s) : CoordinateModule C D :=
  (C.d q.j : ℤ) • cubicUnit C D
      (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2) +
    binomZ (C.d q.j) 2 • quarticUnit C D
      (WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2) -
    Bxxy C D q.j (WeakPair.mk q.i q.k (q.2.1.le.trans q.2.2)) -
    alphaXZ C D q.j q.k q.i

noncomputable def relationVII (q : DoublePrimeTriple C.s) :
    CoordinateModule C D :=
  (C.d q.k : ℤ) • cubicUnit C D
      (WeakTriple.mk q.i q.j q.k q.2.1 q.2.2.le) +
    binomZ (C.d q.k) 2 • quarticUnit C D
      (WeakQuadruple.ijkk q.i q.j q.k q.2.1 q.2.2.le) -
    Bxxy C D q.k (WeakPair.mk q.i q.j q.2.1)

/-- A tagged finite index for all seven relation families. -/
abbrev RelationLabel :=
  Fin C.r ⊕ StrictPair C.s ⊕ (Fin C.s × Fin C.t) ⊕
    (Fin C.s × Fin C.t) ⊕ WeakTriple C.s ⊕
      PrimeTriple C.s ⊕ DoublePrimeTriple C.s

noncomputable def relationValue : RelationLabel C → CoordinateModule C D
  | Sum.inl l => relationI C D l
  | Sum.inr (Sum.inl p) => relationII C D p
  | Sum.inr (Sum.inr (Sum.inl ik)) => relationIII C D ik.1 ik.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ik))) => relationIV C D ik.1 ik.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => relationV C D q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) =>
      relationVI C D q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))) =>
      relationVII C D q

/-- The finite integer linear-combination map whose range is `R`. -/
noncomputable def relationMap :
    (RelationLabel C → ℤ) →ₗ[ℤ] CoordinateModule C D where
  toFun a := ∑ u, a u • relationValue C D u
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- The relation subgroup/submodule `R`. -/
noncomputable def relationSubmodule : Submodule ℤ (CoordinateModule C D) :=
  LinearMap.range (relationMap C D)

set_option maxHeartbeats 1000000 in
theorem relationValue_mem_relationSubmodule (u : RelationLabel C) :
    relationValue C D u ∈ relationSubmodule C D := by
  classical
  refine ⟨fun v => if v = u then 1 else 0, ?_⟩
  rcases u with l | rest
  · simp [relationMap]
  rcases rest with p | rest
  · simp [relationMap]
  rcases rest with ik | rest
  · simp [relationMap]
  rcases rest with ik | rest
  · simp [relationMap]
  rcases rest with q | rest
  · simp [relationMap]
  rcases rest with q | q
  · simp [relationMap]
  · simp [relationMap]

theorem relationI_mem_relationSubmodule (l : Fin C.r) :
    relationI C D l ∈ relationSubmodule C D := by
  simpa [relationValue] using
    relationValue_mem_relationSubmodule C D (Sum.inl l)

theorem relationII_mem_relationSubmodule (p : StrictPair C.s) :
    relationII C D p ∈ relationSubmodule C D := by
  simpa [relationValue] using relationValue_mem_relationSubmodule C D
    (Sum.inr (Sum.inl p))

theorem relationIII_mem_relationSubmodule (i : Fin C.s) (k : Fin C.t) :
    relationIII C D i k ∈ relationSubmodule C D := by
  simpa [relationValue] using relationValue_mem_relationSubmodule C D
    (Sum.inr (Sum.inr (Sum.inl (i, k))))

theorem relationIV_mem_relationSubmodule (i : Fin C.s) (k : Fin C.t) :
    relationIV C D i k ∈ relationSubmodule C D := by
  simpa [relationValue] using relationValue_mem_relationSubmodule C D
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))

theorem relationV_mem_relationSubmodule (q : WeakTriple C.s) :
    relationV C D q ∈ relationSubmodule C D := by
  simpa [relationValue] using relationValue_mem_relationSubmodule C D
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))

theorem relationVI_mem_relationSubmodule (q : PrimeTriple C.s) :
    relationVI C D q ∈ relationSubmodule C D := by
  simpa [relationValue] using relationValue_mem_relationSubmodule C D
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))

theorem relationVII_mem_relationSubmodule (q : DoublePrimeTriple C.s) :
    relationVII C D q ∈ relationSubmodule C D := by
  simpa [relationValue] using relationValue_mem_relationSubmodule C D
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))

/-- The coefficient tuple used in the theorem: the family-I coefficients
plus the six parameter families. -/
noncomputable def relationCoefficientFunction
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t) : RelationLabel C → ℤ
  | Sum.inl l => lambda l
  | Sum.inr (Sum.inl p) => P.u p
  | Sum.inr (Sum.inr (Sum.inl ik)) => P.v ik.1 ik.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ik))) => P.v' ik.1 ik.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => P.w q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) => P.w' q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))) => P.w'' q

noncomputable def relationCombination
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t) :
    CoordinateModule C D :=
  relationMap C D (relationCoefficientFunction C lambda P)

/-- A linear combination of the seven displayed relation families belongs
to the relation submodule by construction.  This is the forward direction
of `mem_relationSubmodule_iff_exists`, exposed separately because it is the
form used in the final theorem. -/
theorem relationCombination_mem_relationSubmodule
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t) :
    relationCombination C D lambda P ∈ relationSubmodule C D := by
  exact ⟨relationCoefficientFunction C lambda P, rfl⟩

/-- J1: membership in `R` is exactly the existence of the coefficients
used later in the recovery argument. -/
theorem mem_relationSubmodule_iff_exists
    (e : CoordinateModule C D) :
    e ∈ relationSubmodule C D ↔
      ∃ lambda : Fin C.r → ℤ, ∃ P : Parameters C.s C.t,
        relationCombination C D lambda P = e := by
  constructor
  · rintro ⟨a, rfl⟩
    let lambda : Fin C.r → ℤ := fun l => a (Sum.inl l)
    let P : Parameters C.s C.t :=
      { u := fun p => a (Sum.inr (Sum.inl p))
        v := fun i k => a (Sum.inr (Sum.inr (Sum.inl (i, k))))
        v' := fun i k => a (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))
        w := fun q => a (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))
        w' := fun q => a (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inl q))))))
        w'' := fun q => a (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr q)))))) }
    refine ⟨lambda, P, ?_⟩
    apply congrArg (relationMap C D)
    funext u
    rcases u with l | p | ik | ik | q | q | q <;> rfl
  · rintro ⟨lambda, P, rfl⟩
    exact ⟨relationCoefficientFunction C lambda P, rfl⟩

end CyclicCoordinates

end Tahara
