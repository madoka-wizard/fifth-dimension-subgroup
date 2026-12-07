import Tahara.Presentation
import Tahara.Parameters
import Tahara.FiniteSums

/-!
# The explicit arithmetic conditions as coordinate equations

This file proves the I-series comparison: the six non-group coordinate
blocks of a relation combination vanish exactly when its parameter tuple
satisfies (T2)--(T15).  All comparisons are made through point-evaluation
linear maps, so cyclic coordinates are interpreted in their actual `ZMod`
modules rather than through chosen integer representatives.
-/

namespace Tahara

variable {G : Type*} [Group G]

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

/-- Split the finite sum over the nested sum type of relation labels into
the seven displayed relation families. -/
theorem relationCombination_eq_family_sums
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t) :
    relationCombination C D lambda P =
      (∑ l, lambda l • relationI C D l) +
      (∑ p, P.u p • relationII C D p) +
      (∑ ik : Fin C.s × Fin C.t,
        P.v ik.1 ik.2 • relationIII C D ik.1 ik.2) +
      (∑ ik : Fin C.s × Fin C.t,
        P.v' ik.1 ik.2 • relationIV C D ik.1 ik.2) +
      (∑ q, P.w q • relationV C D q) +
      (∑ q, P.w' q • relationVI C D q) +
      (∑ q, P.w'' q • relationVII C D q) := by
  classical
  change (∑ u, relationCoefficientFunction C lambda P u •
    relationValue C D u) = _
  simp only [Fintype.sum_sum_type, relationCoefficientFunction, relationValue]
  abel

/-! Point-evaluation maps for the six coordinate blocks retained by `pi`. -/

def cubicAt (q : WeakTriple C.s) : CoordinateModule C D →ₗ[ℤ] ℤ :=
  (LinearMap.proj q).comp (cubicProjection C D)

def mixedAt (i : Fin C.s) (k : Fin C.t) :
    CoordinateModule C D →ₗ[ℤ] ℤ :=
  (LinearMap.proj k).comp ((LinearMap.proj i).comp (mixedProjection C D))

def quarticAt (q : WeakQuadruple C.s) :
    CoordinateModule C D →ₗ[ℤ] ZMod (C.d q.i) :=
  (LinearMap.proj q).comp (quarticProjection C D)

def xxyAt (p : WeakPair C.s) (k : Fin C.t) :
    CoordinateModule C D →ₗ[ℤ] ZMod (Nat.gcd (C.d p.i) (C.e k)) :=
  (LinearMap.proj k).comp ((LinearMap.proj p).comp (xxyProjection C D))

def xzAt (i : Fin C.s) (l : Fin C.r) :
    CoordinateModule C D →ₗ[ℤ] ZMod (Nat.gcd (C.d i) (C.f l)) :=
  (LinearMap.proj l).comp ((LinearMap.proj i).comp (xzProjection C D))

def yyAt (p : WeakPair C.t) :
    CoordinateModule C D →ₗ[ℤ] ZMod (C.e p.i) :=
  (LinearMap.proj p).comp (yyProjection C D)

theorem cubicAt_apply (q : WeakTriple C.s) (e : CoordinateModule C D) :
    cubicAt C D q e = CoordinateModule.cubic C D e q := rfl

theorem mixedAt_apply (i : Fin C.s) (k : Fin C.t)
    (e : CoordinateModule C D) :
    mixedAt C D i k e = CoordinateModule.mixed C D e i k := rfl

theorem quarticAt_apply (q : WeakQuadruple C.s)
    (e : CoordinateModule C D) :
    quarticAt C D q e = CoordinateModule.quartic C D e q := rfl

theorem xxyAt_apply (p : WeakPair C.s) (k : Fin C.t)
    (e : CoordinateModule C D) :
    xxyAt C D p k e = CoordinateModule.xxy C D e p k := rfl

theorem xzAt_apply (i : Fin C.s) (l : Fin C.r)
    (e : CoordinateModule C D) :
    xzAt C D i l e = CoordinateModule.xz C D e i l := rfl

theorem yyAt_apply (p : WeakPair C.t) (e : CoordinateModule C D) :
    yyAt C D p e = CoordinateModule.yy C D e p := rfl

/-! Unit-vector evaluations. -/

@[simp] theorem cubicAt_cubicUnit (q a : WeakTriple C.s) :
    cubicAt C D q (CoordinateModule.cubicUnit C D a) =
      if q = a then 1 else 0 := by
  by_cases h : q = a
  · subst a
    simp only []
    change (Pi.single (M := fun _ : WeakTriple C.s => ℤ) q (1 : ℤ)) q = 1
    rw [Pi.single_eq_same]
  · simp only [if_neg h]
    change (Pi.single (M := fun _ : WeakTriple C.s => ℤ) a (1 : ℤ)) q = 0
    rw [Pi.single_eq_of_ne h]

@[simp] theorem mixedAt_mixedUnit (i a : Fin C.s) (k b : Fin C.t) :
    mixedAt C D i k (CoordinateModule.mixedUnit C D a b) =
      if i = a ∧ k = b then 1 else 0 := by
  change (Pi.single (M := fun _ : Fin C.s => Fin C.t → ℤ) a
    (Pi.single (M := fun _ : Fin C.t => ℤ) b 1)) i k = _
  rw [pi_single_apply_const]
  by_cases hia : i = a
  · simp [hia, pi_single_apply_const]
  · simp [hia]

@[simp] theorem quarticAt_quarticUnit_self (q : WeakQuadruple C.s) :
    quarticAt C D q (CoordinateModule.quarticUnit C D q) = 1 := by
  change (Pi.single (M := fun a : WeakQuadruple C.s => ZMod (C.d a.i))
    q (1 : ZMod (C.d q.i))) q = 1
  rw [Pi.single_eq_same]

@[simp] theorem xxyAt_xxyUnit_self (p : WeakPair C.s) (k : Fin C.t) :
    xxyAt C D p k (CoordinateModule.xxyUnit C D p k) = 1 := by
  change (Pi.single
    (M := fun a : WeakPair C.s =>
      (b : Fin C.t) → ZMod (Nat.gcd (C.d a.i) (C.e b))) p
    (Pi.single
      (M := fun b : Fin C.t => ZMod (Nat.gcd (C.d p.i) (C.e b))) k
      (1 : ZMod (Nat.gcd (C.d p.i) (C.e k))))) p k = 1
  rw [Pi.single_eq_same, Pi.single_eq_same]

@[simp] theorem xzAt_xzUnit_self (i : Fin C.s) (l : Fin C.r) :
    xzAt C D i l (CoordinateModule.xzUnit C D i l) = 1 := by
  change (Pi.single
    (M := fun a : Fin C.s =>
      (b : Fin C.r) → ZMod (Nat.gcd (C.d a) (C.f b))) i
    (Pi.single
      (M := fun b : Fin C.r => ZMod (Nat.gcd (C.d i) (C.f b))) l
      (1 : ZMod (Nat.gcd (C.d i) (C.f l))))) i l = 1
  rw [Pi.single_eq_same, Pi.single_eq_same]

@[simp] theorem yyAt_yyUnit_self (p : WeakPair C.t) :
    yyAt C D p (CoordinateModule.yyUnit C D p) = 1 := by
  change (Pi.single (M := fun a : WeakPair C.t => ZMod (C.e a.i))
    p (1 : ZMod (C.e p.i))) p = 1
  rw [Pi.single_eq_same]

/-! A relation supported in another coordinate block evaluates to zero.
These are definitional facts, recorded once so later relation calculations
can stay at the linear-map level. -/

@[simp] theorem cubicAt_mixedUnit (q : WeakTriple C.s) (i : Fin C.s)
    (k : Fin C.t) : cubicAt C D q (CoordinateModule.mixedUnit C D i k) = 0 := rfl
@[simp] theorem cubicAt_freeZUnit (q : WeakTriple C.s) (l : Fin C.r) :
    cubicAt C D q (CoordinateModule.freeZUnit C D l) = 0 := rfl
@[simp] theorem cubicAt_quarticUnit (q : WeakTriple C.s) (a : WeakQuadruple C.s) :
    cubicAt C D q (CoordinateModule.quarticUnit C D a) = 0 := rfl
@[simp] theorem cubicAt_xxyUnit (q : WeakTriple C.s) (p : WeakPair C.s)
    (k : Fin C.t) : cubicAt C D q (CoordinateModule.xxyUnit C D p k) = 0 := rfl
@[simp] theorem cubicAt_xzUnit (q : WeakTriple C.s) (i : Fin C.s) (l : Fin C.r) :
    cubicAt C D q (CoordinateModule.xzUnit C D i l) = 0 := rfl
@[simp] theorem cubicAt_yyUnit (q : WeakTriple C.s) (p : WeakPair C.t) :
    cubicAt C D q (CoordinateModule.yyUnit C D p) = 0 := rfl
@[simp] theorem cubicAt_centralElement (q : WeakTriple C.s) (h : gamma G 4) :
    cubicAt C D q (CoordinateModule.centralElement C D h) = 0 := rfl

@[simp] theorem mixedAt_cubicUnit (i : Fin C.s) (k : Fin C.t)
    (q : WeakTriple C.s) : mixedAt C D i k (CoordinateModule.cubicUnit C D q) = 0 := rfl
@[simp] theorem mixedAt_freeZUnit (i : Fin C.s) (k : Fin C.t) (l : Fin C.r) :
    mixedAt C D i k (CoordinateModule.freeZUnit C D l) = 0 := rfl
@[simp] theorem mixedAt_quarticUnit (i : Fin C.s) (k : Fin C.t)
    (q : WeakQuadruple C.s) : mixedAt C D i k (CoordinateModule.quarticUnit C D q) = 0 := rfl
@[simp] theorem mixedAt_xxyUnit (i : Fin C.s) (k : Fin C.t)
    (p : WeakPair C.s) (b : Fin C.t) :
    mixedAt C D i k (CoordinateModule.xxyUnit C D p b) = 0 := rfl
@[simp] theorem mixedAt_xzUnit (i : Fin C.s) (k : Fin C.t)
    (a : Fin C.s) (l : Fin C.r) : mixedAt C D i k (CoordinateModule.xzUnit C D a l) = 0 := rfl
@[simp] theorem mixedAt_yyUnit (i : Fin C.s) (k : Fin C.t) (p : WeakPair C.t) :
    mixedAt C D i k (CoordinateModule.yyUnit C D p) = 0 := rfl
@[simp] theorem mixedAt_centralElement (i : Fin C.s) (k : Fin C.t)
    (h : gamma G 4) : mixedAt C D i k (CoordinateModule.centralElement C D h) = 0 := rfl

@[simp] theorem quarticAt_cubicUnit (q : WeakQuadruple C.s) (a : WeakTriple C.s) :
    quarticAt C D q (CoordinateModule.cubicUnit C D a) = 0 := rfl
@[simp] theorem quarticAt_mixedUnit (q : WeakQuadruple C.s) (i : Fin C.s)
    (k : Fin C.t) : quarticAt C D q (CoordinateModule.mixedUnit C D i k) = 0 := rfl
@[simp] theorem quarticAt_freeZUnit (q : WeakQuadruple C.s) (l : Fin C.r) :
    quarticAt C D q (CoordinateModule.freeZUnit C D l) = 0 := rfl
@[simp] theorem quarticAt_xxyUnit (q : WeakQuadruple C.s) (p : WeakPair C.s)
    (k : Fin C.t) : quarticAt C D q (CoordinateModule.xxyUnit C D p k) = 0 := rfl
@[simp] theorem quarticAt_xzUnit (q : WeakQuadruple C.s) (i : Fin C.s)
    (l : Fin C.r) : quarticAt C D q (CoordinateModule.xzUnit C D i l) = 0 := rfl
@[simp] theorem quarticAt_yyUnit (q : WeakQuadruple C.s) (p : WeakPair C.t) :
    quarticAt C D q (CoordinateModule.yyUnit C D p) = 0 := rfl
@[simp] theorem quarticAt_centralElement (q : WeakQuadruple C.s) (h : gamma G 4) :
    quarticAt C D q (CoordinateModule.centralElement C D h) = 0 := rfl

@[simp] theorem xxyAt_cubicUnit (p : WeakPair C.s) (k : Fin C.t)
    (q : WeakTriple C.s) : xxyAt C D p k (CoordinateModule.cubicUnit C D q) = 0 := rfl
@[simp] theorem xxyAt_mixedUnit (p : WeakPair C.s) (k : Fin C.t)
    (i : Fin C.s) (b : Fin C.t) : xxyAt C D p k (CoordinateModule.mixedUnit C D i b) = 0 := rfl
@[simp] theorem xxyAt_freeZUnit (p : WeakPair C.s) (k : Fin C.t) (l : Fin C.r) :
    xxyAt C D p k (CoordinateModule.freeZUnit C D l) = 0 := rfl
@[simp] theorem xxyAt_quarticUnit (p : WeakPair C.s) (k : Fin C.t)
    (q : WeakQuadruple C.s) : xxyAt C D p k (CoordinateModule.quarticUnit C D q) = 0 := rfl
@[simp] theorem xxyAt_xzUnit (p : WeakPair C.s) (k : Fin C.t)
    (i : Fin C.s) (l : Fin C.r) : xxyAt C D p k (CoordinateModule.xzUnit C D i l) = 0 := rfl
@[simp] theorem xxyAt_yyUnit (p : WeakPair C.s) (k : Fin C.t) (a : WeakPair C.t) :
    xxyAt C D p k (CoordinateModule.yyUnit C D a) = 0 := rfl
@[simp] theorem xxyAt_centralElement (p : WeakPair C.s) (k : Fin C.t)
    (h : gamma G 4) : xxyAt C D p k (CoordinateModule.centralElement C D h) = 0 := rfl

@[simp] theorem xzAt_cubicUnit (i : Fin C.s) (l : Fin C.r) (q : WeakTriple C.s) :
    xzAt C D i l (CoordinateModule.cubicUnit C D q) = 0 := rfl
@[simp] theorem xzAt_mixedUnit (i : Fin C.s) (l : Fin C.r)
    (a : Fin C.s) (k : Fin C.t) : xzAt C D i l (CoordinateModule.mixedUnit C D a k) = 0 := rfl
@[simp] theorem xzAt_freeZUnit (i : Fin C.s) (l b : Fin C.r) :
    xzAt C D i l (CoordinateModule.freeZUnit C D b) = 0 := rfl
@[simp] theorem xzAt_quarticUnit (i : Fin C.s) (l : Fin C.r)
    (q : WeakQuadruple C.s) : xzAt C D i l (CoordinateModule.quarticUnit C D q) = 0 := rfl
@[simp] theorem xzAt_xxyUnit (i : Fin C.s) (l : Fin C.r)
    (p : WeakPair C.s) (k : Fin C.t) : xzAt C D i l (CoordinateModule.xxyUnit C D p k) = 0 := rfl
@[simp] theorem xzAt_yyUnit (i : Fin C.s) (l : Fin C.r) (p : WeakPair C.t) :
    xzAt C D i l (CoordinateModule.yyUnit C D p) = 0 := rfl
@[simp] theorem xzAt_centralElement (i : Fin C.s) (l : Fin C.r) (h : gamma G 4) :
    xzAt C D i l (CoordinateModule.centralElement C D h) = 0 := rfl

@[simp] theorem yyAt_cubicUnit (p : WeakPair C.t) (q : WeakTriple C.s) :
    yyAt C D p (CoordinateModule.cubicUnit C D q) = 0 := rfl
@[simp] theorem yyAt_mixedUnit (p : WeakPair C.t) (i : Fin C.s) (k : Fin C.t) :
    yyAt C D p (CoordinateModule.mixedUnit C D i k) = 0 := rfl
@[simp] theorem yyAt_freeZUnit (p : WeakPair C.t) (l : Fin C.r) :
    yyAt C D p (CoordinateModule.freeZUnit C D l) = 0 := rfl
@[simp] theorem yyAt_quarticUnit (p : WeakPair C.t) (q : WeakQuadruple C.s) :
    yyAt C D p (CoordinateModule.quarticUnit C D q) = 0 := rfl
@[simp] theorem yyAt_xxyUnit (p : WeakPair C.t) (a : WeakPair C.s) (k : Fin C.t) :
    yyAt C D p (CoordinateModule.xxyUnit C D a k) = 0 := rfl
@[simp] theorem yyAt_xzUnit (p : WeakPair C.t) (i : Fin C.s) (l : Fin C.r) :
    yyAt C D p (CoordinateModule.xzUnit C D i l) = 0 := rfl
@[simp] theorem yyAt_centralElement (p : WeakPair C.t) (h : gamma G 4) :
    yyAt C D p (CoordinateModule.centralElement C D h) = 0 := rfl

/-! ## Cubic coordinates (T2--T5) -/

@[simp] theorem cubicAt_relationI (q : WeakTriple C.s) (l : Fin C.r) :
    cubicAt C D q (relationI C D l) = 0 := by
  simp only [relationI, map_sub, map_zsmul]
  simp

theorem cubicAt_relationII (q : WeakTriple C.s) (p : StrictPair C.s) :
    cubicAt C D q (relationII C D p) =
      (if q = WeakTriple.iij p.i p.j p.2 then
        (C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 2 else 0) -
      (if q = WeakTriple.ijj p.i p.j p.2 then
        binomZ (C.d p.j) 2 else 0) := by
  classical
  simp only [relationII, map_sub, map_add, map_zsmul, Bmixed,
    alphaFreeZ, alphaXZ, Cxz, map_sum]
  simp [cubicAt_cubicUnit]

@[simp] theorem cubicAt_relationIII (q : WeakTriple C.s)
    (i : Fin C.s) (k : Fin C.t) :
    cubicAt C D q (relationIII C D i k) = 0 := by
  simp only [relationIII, map_sub, map_add, map_zsmul, Byy, centralK,
    map_sum]
  simp
  apply Finset.sum_eq_zero
  intro l _
  split
  · change cubicAt C D q
        ((C.b i l : ℤ) • CoordinateModule.centralElement C D
          (yyCommutator C (StrictPair.mk k l ‹k < l›))) = 0
    rw [map_zsmul]
    simp
  · simp

@[simp] theorem cubicAt_relationIV (q : WeakTriple C.s)
    (i : Fin C.s) (k : Fin C.t) :
    cubicAt C D q (relationIV C D i k) = 0 := by
  simp only [relationIV, map_sub, map_zsmul, DeltaXZ, map_sum]
  simp

theorem cubicAt_relationV (q a : WeakTriple C.s) :
    cubicAt C D q (relationV C D a) =
      if q = a then C.d a.i else 0 := by
  classical
  simp only [relationV, map_sub, map_add, map_zsmul, Bxxy, alphaXZ,
    map_sum]
  simp [cubicAt_cubicUnit]

theorem cubicAt_relationVI (q : WeakTriple C.s) (a : PrimeTriple C.s) :
    cubicAt C D q (relationVI C D a) =
      if q = WeakTriple.mk a.i a.j a.k a.2.1.le a.2.2 then
        C.d a.j else 0 := by
  classical
  simp only [relationVI, map_sub, map_add, map_zsmul, Bxxy, alphaXZ,
    map_sum]
  simp [cubicAt_cubicUnit]

theorem cubicAt_relationVII (q : WeakTriple C.s)
    (a : DoublePrimeTriple C.s) :
    cubicAt C D q (relationVII C D a) =
      if q = WeakTriple.mk a.i a.j a.k a.2.1 a.2.2.le then
        C.d a.k else 0 := by
  classical
  simp only [relationVII, map_sub, map_add, map_zsmul, Bxxy, map_sum]
  simp [cubicAt_cubicUnit]

set_option maxHeartbeats 800000 in
theorem cubic_relationCombination_iii
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t) (i : Fin C.s) :
    cubicAt C D (WeakTriple.iii i) (relationCombination C D lambda P) =
      (C.d i : ℤ) * P.w (WeakTriple.iii i) := by
  classical
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, cubicAt_relationI,
    cubicAt_relationII, cubicAt_relationIII, cubicAt_relationIV,
    cubicAt_relationV, cubicAt_relationVI, cubicAt_relationVII,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
  have hII : (∑ p, P.u p *
      ((if WeakTriple.iii i = WeakTriple.iij p.i p.j p.2 then
          (C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 2 else 0) -
        (if WeakTriple.iii i = WeakTriple.ijj p.i p.j p.2 then
          binomZ (C.d p.j) 2 else 0))) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hiij : WeakTriple.iii i ≠ WeakTriple.iij p.i p.j p.2 := by
      intro h
      have hi := congrArg WeakTriple.i h
      have hk := congrArg WeakTriple.k h
      change i = p.i at hi
      change i = p.j at hk
      exact (ne_of_lt p.2) (hi.symm.trans hk)
    have hijj : WeakTriple.iii i ≠ WeakTriple.ijj p.i p.j p.2 := by
      intro h
      have hi := congrArg WeakTriple.i h
      have hj := congrArg WeakTriple.j h
      change i = p.i at hi
      change i = p.j at hj
      exact (ne_of_lt p.2) (hi.symm.trans hj)
    simp [hiij, hijj]
  have hVI : (∑ a : PrimeTriple C.s,
      P.w' a * (↑(if WeakTriple.iii i =
          WeakTriple.mk a.i a.j a.k a.2.1.le a.2.2 then
        C.d a.j else 0) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : WeakTriple.iii i ≠
        WeakTriple.mk a.i a.j a.k a.2.1.le a.2.2 := by
      intro h
      have hi := congrArg WeakTriple.i h
      have hj := congrArg WeakTriple.j h
      change i = a.i at hi
      change i = a.j at hj
      exact (ne_of_lt a.2.1) (hi.symm.trans hj)
    simp [hne]
  have hVII : (∑ a : DoublePrimeTriple C.s,
      P.w'' a * (↑(if WeakTriple.iii i =
          WeakTriple.mk a.i a.j a.k a.2.1 a.2.2.le then
        C.d a.k else 0) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : WeakTriple.iii i ≠
        WeakTriple.mk a.i a.j a.k a.2.1 a.2.2.le := by
      intro h
      have hj := congrArg WeakTriple.j h
      have hk := congrArg WeakTriple.k h
      change i = a.j at hj
      change i = a.k at hk
      exact (ne_of_lt a.2.2) (hj.symm.trans hk)
    simp [hne]
  rw [hII, hVI, hVII]
  simp only [zero_add, add_zero]
  rw [Finset.sum_eq_single (WeakTriple.iii i)]
  · simp [WeakTriple.iii, WeakTriple.mk, WeakTriple.i]
    ring
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

set_option maxHeartbeats 800000 in
theorem cubic_relationCombination_iij
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i j : Fin C.s) (hij : i < j) :
    cubicAt C D (WeakTriple.iij i j hij)
        (relationCombination C D lambda P) =
      P.u (StrictPair.mk i j hij) * (C.dRatio i j : ℤ) *
          binomZ (C.d i) 2 +
        (C.d i : ℤ) * P.w (WeakTriple.iij i j hij) +
        (C.d j : ℤ) * P.w'' (DoublePrimeTriple.iij i j hij) := by
  classical
  let p0 := StrictPair.mk i j hij
  let q0 := WeakTriple.iij i j hij
  let d0 := DoublePrimeTriple.iij i j hij
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, cubicAt_relationI,
    cubicAt_relationII, cubicAt_relationIII, cubicAt_relationIV,
    cubicAt_relationV, cubicAt_relationVI, cubicAt_relationVII,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
  have hII : (∑ p, P.u p *
      ((if q0 = strictPairToIij p then
          (C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 2 else 0) -
        (if q0 = strictPairToIjj p then
          binomZ (C.d p.j) 2 else 0))) =
      P.u p0 * (C.dRatio i j : ℤ) * binomZ (C.d i) 2 := by
    have hwrong : ∀ p : StrictPair C.s, q0 ≠ strictPairToIjj p := by
      intro p h
      have hj := congrArg WeakTriple.j h
      have hk := congrArg WeakTriple.k h
      change i = p.j at hj
      change j = p.j at hk
      exact (ne_of_lt hij) (hj.trans hk.symm)
    simp_rw [show ∀ p : StrictPair C.s,
        (if q0 = strictPairToIjj p then binomZ (C.d p.j) 2 else 0) = 0
      from fun p => if_neg (hwrong p)]
    simp only [sub_zero]
    have hq : q0 = strictPairToIij p0 := by rfl
    rw [Finset.sum_eq_single p0]
    · simp [hq]
      change P.u p0 *
        ((C.dRatio i j : ℤ) * binomZ (C.d i) 2) =
          P.u p0 * (C.dRatio i j : ℤ) * binomZ (C.d i) 2
      ring
    · intro p _ hp
      have hne : q0 ≠ strictPairToIij p := fun h =>
        hp (strictPairToIij_injective (hq.symm.trans h)).symm
      simp [hne]
    · simp
  have hV : (∑ q : WeakTriple C.s,
      P.w q * (↑(if q0 = q then C.d q.i else 0) : ℤ)) =
      P.w q0 * (C.d i : ℤ) := by
    rw [Finset.sum_eq_single q0]
    · simp only []
      change P.w q0 * (C.d i : ℤ) = _
      rfl
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  have hVI : (∑ a : PrimeTriple C.s,
      P.w' a * (↑(if q0 = primeToWeak a then C.d a.j else 0) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ primeToWeak a := by
      intro h
      have hi := congrArg WeakTriple.i h
      have hj := congrArg WeakTriple.j h
      change i = a.i at hi
      change i = a.j at hj
      exact (ne_of_lt a.2.1) (hi.symm.trans hj)
    simp [hne]
  have hVII : (∑ a : DoublePrimeTriple C.s,
      P.w'' a * (↑(if q0 = doublePrimeToWeak a then C.d a.k else 0) : ℤ)) =
      P.w'' d0 * (C.d j : ℤ) := by
    have hq : q0 = doublePrimeToWeak d0 := by rfl
    simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
    rw [hq]
    exact sum_if_eq_of_injective doublePrimeToWeak
      doublePrimeToWeak_injective d0 _
  change _ = P.u p0 * (C.dRatio i j : ℤ) * binomZ (C.d i) 2 +
    (C.d i : ℤ) * P.w q0 + (C.d j : ℤ) * P.w'' d0
  dsimp [p0, q0, d0] at hII hV hVI hVII ⊢
  simp only [strictPairToIij, strictPairToIjj, primeToWeak,
    doublePrimeToWeak] at hII hVI hVII
  rw [hII, hV, hVI, hVII]
  ring

set_option maxHeartbeats 800000 in
theorem cubic_relationCombination_ijj
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i j : Fin C.s) (hij : i < j) :
    cubicAt C D (WeakTriple.ijj i j hij)
        (relationCombination C D lambda P) =
      -P.u (StrictPair.mk i j hij) * binomZ (C.d j) 2 +
        (C.d i : ℤ) * P.w (WeakTriple.ijj i j hij) +
        (C.d j : ℤ) * P.w' (PrimeTriple.ijj i j hij) := by
  classical
  let p0 := StrictPair.mk i j hij
  let q0 := WeakTriple.ijj i j hij
  let a0 := PrimeTriple.ijj i j hij
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, cubicAt_relationI,
    cubicAt_relationII, cubicAt_relationIII, cubicAt_relationIV,
    cubicAt_relationV, cubicAt_relationVI, cubicAt_relationVII,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
  have hII : (∑ p, P.u p *
      ((if q0 = strictPairToIij p then
          (C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 2 else 0) -
        (if q0 = strictPairToIjj p then
          binomZ (C.d p.j) 2 else 0))) =
      -P.u p0 * binomZ (C.d j) 2 := by
    have hwrong : ∀ p : StrictPair C.s, q0 ≠ strictPairToIij p := by
      intro p h
      have hi := congrArg WeakTriple.i h
      have hj := congrArg WeakTriple.j h
      change i = p.i at hi
      change j = p.i at hj
      exact (ne_of_lt hij) (hi.trans hj.symm)
    simp_rw [show ∀ p : StrictPair C.s,
        (if q0 = strictPairToIij p then
          (C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 2 else 0) = 0
      from fun p => if_neg (hwrong p)]
    simp only [zero_sub, mul_neg]
    have hq : q0 = strictPairToIjj p0 := by rfl
    rw [Finset.sum_eq_single p0]
    · rw [if_pos hq]
      change -(P.u p0 * binomZ (C.d j) 2) = _
      ring
    · intro p _ hp
      have hne : q0 ≠ strictPairToIjj p := fun h =>
        hp (strictPairToIjj_injective (hq.symm.trans h)).symm
      simp [hne]
    · simp
  have hV : (∑ q : WeakTriple C.s,
      P.w q * (↑(if q0 = q then C.d q.i else 0) : ℤ)) =
      P.w q0 * (C.d i : ℤ) := by
    rw [Finset.sum_eq_single q0]
    · rw [if_pos rfl]
      change P.w q0 * (C.d i : ℤ) = _
      rfl
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  have hVI : (∑ a : PrimeTriple C.s,
      P.w' a * (↑(if q0 = primeToWeak a then C.d a.j else 0) : ℤ)) =
      P.w' a0 * (C.d j : ℤ) := by
    have hq : q0 = primeToWeak a0 := by rfl
    simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
    rw [hq]
    exact sum_if_eq_of_injective primeToWeak primeToWeak_injective a0 _
  have hVII : (∑ a : DoublePrimeTriple C.s,
      P.w'' a * (↑(if q0 = doublePrimeToWeak a then C.d a.k else 0) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ doublePrimeToWeak a := by
      intro h
      have hj := congrArg WeakTriple.j h
      have hk := congrArg WeakTriple.k h
      change j = a.j at hj
      change j = a.k at hk
      exact (ne_of_lt a.2.2) (hj.symm.trans hk)
    simp [hne]
  change _ = -P.u p0 * binomZ (C.d j) 2 +
    (C.d i : ℤ) * P.w q0 + (C.d j : ℤ) * P.w' a0
  dsimp [p0, q0, a0] at hII hV hVI hVII ⊢
  simp only [strictPairToIij, strictPairToIjj, primeToWeak,
    doublePrimeToWeak] at hII hVI hVII
  rw [hII, hV, hVI, hVII]
  ring

set_option maxHeartbeats 800000 in
theorem cubic_relationCombination_strict
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (q : StrictTriple C.s) :
    cubicAt C D
        (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2.le)
        (relationCombination C D lambda P) =
      (C.d q.i : ℤ) *
          P.w (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2.le) +
        (C.d q.j : ℤ) *
          P.w' (PrimeTriple.mk q.i q.j q.k q.2.1 q.2.2.le) +
        (C.d q.k : ℤ) *
          P.w'' (DoublePrimeTriple.mk q.i q.j q.k q.2.1.le q.2.2) := by
  classical
  let q0 := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2.le
  let a0 := PrimeTriple.mk q.i q.j q.k q.2.1 q.2.2.le
  let b0 := DoublePrimeTriple.mk q.i q.j q.k q.2.1.le q.2.2
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, cubicAt_relationI,
    cubicAt_relationII, cubicAt_relationIII, cubicAt_relationIV,
    cubicAt_relationV, cubicAt_relationVI, cubicAt_relationVII,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
  have hII : (∑ p, P.u p *
      ((if q0 = strictPairToIij p then
          (C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 2 else 0) -
        (if q0 = strictPairToIjj p then
          binomZ (C.d p.j) 2 else 0))) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hiij : q0 ≠ strictPairToIij p := by
      intro h
      have hj := congrArg WeakTriple.j h
      have hk := congrArg WeakTriple.k h
      change q.j = p.i at hj
      change q.k = p.j at hk
      have hi := congrArg WeakTriple.i h
      change q.i = p.i at hi
      exact (ne_of_lt q.2.1) (hi.trans hj.symm)
    have hijj : q0 ≠ strictPairToIjj p := by
      intro h
      have hj := congrArg WeakTriple.j h
      have hk := congrArg WeakTriple.k h
      change q.j = p.j at hj
      change q.k = p.j at hk
      exact (ne_of_lt q.2.2) (hj.trans hk.symm)
    simp [hiij, hijj]
  have hV : (∑ a : WeakTriple C.s,
      P.w a * (↑(if q0 = a then C.d a.i else 0) : ℤ)) =
      P.w q0 * (C.d q.i : ℤ) := by
    rw [Finset.sum_eq_single q0]
    · rw [if_pos rfl]
      change P.w q0 * (C.d q.i : ℤ) = _
      rfl
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  have hVI : (∑ a : PrimeTriple C.s,
      P.w' a * (↑(if q0 = primeToWeak a then C.d a.j else 0) : ℤ)) =
      P.w' a0 * (C.d q.j : ℤ) := by
    have hq : q0 = primeToWeak a0 := by rfl
    simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
    rw [hq]
    exact sum_if_eq_of_injective primeToWeak primeToWeak_injective a0 _
  have hVII : (∑ a : DoublePrimeTriple C.s,
      P.w'' a * (↑(if q0 = doublePrimeToWeak a then C.d a.k else 0) : ℤ)) =
      P.w'' b0 * (C.d q.k : ℤ) := by
    have hq : q0 = doublePrimeToWeak b0 := by rfl
    simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
    rw [hq]
    exact sum_if_eq_of_injective doublePrimeToWeak
      doublePrimeToWeak_injective b0 _
  change _ = (C.d q.i : ℤ) * P.w q0 +
    (C.d q.j : ℤ) * P.w' a0 + (C.d q.k : ℤ) * P.w'' b0
  dsimp [q0, a0, b0] at hII hV hVI hVII ⊢
  simp only [strictPairToIij, strictPairToIjj, primeToWeak,
    doublePrimeToWeak] at hII hVI hVII
  rw [hII, hV, hVI, hVII]
  ring

/-! ## Evaluating the linear abbreviations -/

theorem mixedAt_Bmixed (i : Fin C.s) (k : Fin C.t) (a b : Fin C.s) :
    mixedAt C D i k (Bmixed C D a b) =
      if i = b then C.b a k else 0 := by
  classical
  simp only [Bmixed, map_sum, map_zsmul]
  by_cases h : i = b
  · subst b
    simp []
  · simp [h]

@[simp] theorem mixedAt_Cxz (i : Fin C.s) (k : Fin C.t)
    (a b : Fin C.s) : mixedAt C D i k (Cxz C D a b) = 0 := by
  simp only [Cxz, map_sum, map_zsmul]
  simp

@[simp] theorem mixedAt_alphaFreeZ (i : Fin C.s) (k : Fin C.t)
    (a b : Fin C.s) : mixedAt C D i k (alphaFreeZ C D a b) = 0 := by
  simp only [alphaFreeZ, map_sum, map_zsmul]
  simp

@[simp] theorem mixedAt_alphaXZ (i : Fin C.s) (k : Fin C.t)
    (a b c : Fin C.s) : mixedAt C D i k (alphaXZ C D a b c) = 0 := by
  simp only [alphaXZ, map_sum, map_zsmul]
  simp

@[simp] theorem mixedAt_Bxxy (i : Fin C.s) (k : Fin C.t)
    (a : Fin C.s) (p : WeakPair C.s) :
    mixedAt C D i k (Bxxy C D a p) = 0 := by
  simp only [Bxxy, map_sum, map_zsmul]
  simp

@[simp] theorem mixedAt_Byy (i : Fin C.s) (k : Fin C.t)
    (a : Fin C.s) (b : Fin C.t) : mixedAt C D i k (Byy C D a b) = 0 := by
  simp only [Byy, map_sum, map_zsmul]
  simp

@[simp] theorem mixedAt_centralK (i : Fin C.s) (k : Fin C.t)
    (a : Fin C.s) (b : Fin C.t) : mixedAt C D i k (centralK C D a b) = 0 := by
  simp only [centralK, map_sum]
  apply Finset.sum_eq_zero
  intro l _
  split
  · rw [map_zsmul]
    simp
  · simp

@[simp] theorem mixedAt_DeltaXZ (i : Fin C.s) (k b : Fin C.t)
    (a : Fin C.s) : mixedAt C D i k (DeltaXZ C D b a) = 0 := by
  simp only [DeltaXZ, map_sum, map_zsmul]
  simp

/-! ## Mixed coordinates (T6) -/

@[simp] theorem mixedAt_relationI (i : Fin C.s) (k : Fin C.t)
    (l : Fin C.r) : mixedAt C D i k (relationI C D l) = 0 := by
  simp only [relationI, map_sub, map_zsmul]
  simp

theorem mixedAt_relationII (i : Fin C.s) (k : Fin C.t)
    (p : StrictPair C.s) :
    mixedAt C D i k (relationII C D p) =
      (if i = p.i then C.b p.j k else 0) -
        (C.dRatio p.i p.j : ℤ) * (if i = p.j then C.b p.i k else 0) := by
  classical
  simp only [relationII, map_sub, map_add, map_zsmul, 
    mixedAt_Bmixed]
  simp

theorem mixedAt_relationIII (i : Fin C.s) (k : Fin C.t)
    (a : Fin C.s) (b : Fin C.t) :
    mixedAt C D i k (relationIII C D a b) =
      if i = a ∧ k = b then C.d a else 0 := by
  classical
  simp only [relationIII, map_sub, map_add, map_zsmul]
  simp []

theorem mixedAt_relationIV (i : Fin C.s) (k : Fin C.t)
    (a : Fin C.s) (b : Fin C.t) :
    mixedAt C D i k (relationIV C D a b) =
      if i = a ∧ k = b then C.e b else 0 := by
  classical
  simp only [relationIV, map_sub, map_zsmul]
  simp []

@[simp] theorem mixedAt_relationV (i : Fin C.s) (k : Fin C.t)
    (q : WeakTriple C.s) : mixedAt C D i k (relationV C D q) = 0 := by
  simp only [relationV, map_sub, map_add, map_zsmul]
  simp

@[simp] theorem mixedAt_relationVI (i : Fin C.s) (k : Fin C.t)
    (q : PrimeTriple C.s) : mixedAt C D i k (relationVI C D q) = 0 := by
  simp only [relationVI, map_sub, map_add, map_zsmul]
  simp

@[simp] theorem mixedAt_relationVII (i : Fin C.s) (k : Fin C.t)
    (q : DoublePrimeTriple C.s) : mixedAt C D i k (relationVII C D q) = 0 := by
  simp only [relationVII, map_sub, map_add, map_zsmul]
  simp

set_option maxHeartbeats 800000 in
theorem mixed_relationCombination
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i : Fin C.s) (k : Fin C.t) :
    mixedAt C D i k (relationCombination C D lambda P) =
      (∑ h : Fin C.s, if hih : i < h then
          P.u (StrictPair.mk i h hih) * C.b h k else 0) -
        (∑ h : Fin C.s, if hhi : h < i then
          P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) * C.b h k else 0) +
        (C.d i : ℤ) * P.v i k + (C.e k : ℤ) * P.v' i k := by
  classical
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, mixedAt_relationI,
    mixedAt_relationII, mixedAt_relationIII, mixedAt_relationIV,
    mixedAt_relationV, mixedAt_relationVI, mixedAt_relationVII,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  have hII : (∑ p : StrictPair C.s, P.u p *
      ((if i = p.i then C.b p.j k else 0) -
        (C.dRatio p.i p.j : ℤ) * (if i = p.j then C.b p.i k else 0))) =
      (∑ h : Fin C.s, if hih : i < h then
          P.u (StrictPair.mk i h hih) * C.b h k else 0) -
        (∑ h : Fin C.s, if hhi : h < i then
          P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) * C.b h k else 0) := by
    simp_rw [mul_sub, mul_ite, mul_zero]
    rw [Finset.sum_sub_distrib]
    rw [sum_strictPair_first, sum_strictPair_second]
    apply congrArg₂ Sub.sub
    · apply Finset.sum_congr rfl
      intro h _
      split <;> rfl
    · apply Finset.sum_congr rfl
      intro h _
      split
      · simp only [StrictPair.i, StrictPair.j, StrictPair.mk]
        ring
      · rfl
  rw [hII]
  have hv : (∑ x : Fin C.s × Fin C.t,
      if i = x.1 ∧ k = x.2 then P.v x.1 x.2 * (C.d x.1 : ℤ) else 0) =
      P.v i k * (C.d i : ℤ) := by
    simpa [Prod.ext_iff] using
      (sum_if_eq_of_injective (fun x : Fin C.s × Fin C.t => x)
        Function.injective_id (i, k)
        (fun x => P.v x.1 x.2 * (C.d x.1 : ℤ)))
  have hv' : (∑ x : Fin C.s × Fin C.t,
      if i = x.1 ∧ k = x.2 then P.v' x.1 x.2 * (C.e x.2 : ℤ) else 0) =
      P.v' i k * (C.e k : ℤ) := by
    simpa [Prod.ext_iff] using
      (sum_if_eq_of_injective (fun x : Fin C.s × Fin C.t => x)
        Function.injective_id (i, k)
        (fun x => P.v' x.1 x.2 * (C.e x.2 : ℤ)))
  simp_rw [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  rw [hv, hv']
  ring

/-! ## Quartic coordinates (T7--T10) -/

def strictPairToIiij {n : ℕ} (p : StrictPair n) : WeakQuadruple n :=
  WeakQuadruple.iiij p.i p.j p.2.le

def strictPairToIjjj {n : ℕ} (p : StrictPair n) : WeakQuadruple n :=
  WeakQuadruple.ijjj p.i p.j p.2.le

def weakTripleToIijk {n : ℕ} (q : WeakTriple n) : WeakQuadruple n :=
  WeakQuadruple.iijk q.i q.j q.k q.2.1 q.2.2

def primeTripleToIjjk {n : ℕ} (q : PrimeTriple n) : WeakQuadruple n :=
  WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2

def doublePrimeTripleToIjkk {n : ℕ} (q : DoublePrimeTriple n) :
    WeakQuadruple n :=
  WeakQuadruple.ijkk q.i q.j q.k q.2.1 q.2.2.le

theorem strictPairToIiij_injective {n : ℕ} :
    Function.Injective (@strictPairToIiij n) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (congrArg WeakQuadruple.i h) (congrArg WeakQuadruple.l h)

theorem strictPairToIjjj_injective {n : ℕ} :
    Function.Injective (@strictPairToIjjj n) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (congrArg WeakQuadruple.i h) (congrArg WeakQuadruple.l h)

theorem weakTripleToIijk_injective {n : ℕ} :
    Function.Injective (@weakTripleToIijk n) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (congrArg WeakQuadruple.i h)
    (Prod.ext (congrArg WeakQuadruple.k h) (congrArg WeakQuadruple.l h))

theorem primeTripleToIjjk_injective {n : ℕ} :
    Function.Injective (@primeTripleToIjjk n) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (congrArg WeakQuadruple.i h)
    (Prod.ext (congrArg WeakQuadruple.j h) (congrArg WeakQuadruple.l h))

theorem doublePrimeTripleToIjkk_injective {n : ℕ} :
    Function.Injective (@doublePrimeTripleToIjkk n) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (congrArg WeakQuadruple.i h)
    (Prod.ext (congrArg WeakQuadruple.j h) (congrArg WeakQuadruple.k h))

theorem quarticAt_quarticUnit_of_ne (q a : WeakQuadruple C.s)
    (h : q ≠ a) :
    quarticAt C D q (CoordinateModule.quarticUnit C D a) = 0 := by
  change (Pi.single
    (M := fun b : WeakQuadruple C.s => ZMod (C.d b.i)) a
    (1 : ZMod (C.d a.i))) q = 0
  rw [Pi.single_eq_of_ne h]

theorem quarticAt_zsmul_quarticUnit (q a : WeakQuadruple C.s) (n : ℤ) :
    quarticAt C D q (n • CoordinateModule.quarticUnit C D a) =
      if q = a then (n : ZMod (C.d q.i)) else 0 := by
  rw [map_zsmul]
  by_cases h : q = a
  · subst a
    rw [quarticAt_quarticUnit_self]
    simp
  · rw [quarticAt_quarticUnit_of_ne C D q a h]
    simp [h]

@[simp] theorem quarticAt_Bmixed (q : WeakQuadruple C.s) (a b : Fin C.s) :
    quarticAt C D q (Bmixed C D a b) = 0 := by
  simp only [Bmixed, map_sum, map_zsmul]
  simp

@[simp] theorem quarticAt_Bxxy (q : WeakQuadruple C.s) (a : Fin C.s)
    (p : WeakPair C.s) : quarticAt C D q (Bxxy C D a p) = 0 := by
  simp only [Bxxy, map_sum, map_zsmul]
  simp

@[simp] theorem quarticAt_Cxz (q : WeakQuadruple C.s) (a b : Fin C.s) :
    quarticAt C D q (Cxz C D a b) = 0 := by
  simp only [Cxz, map_sum, map_zsmul]
  simp

@[simp] theorem quarticAt_DeltaXZ (q : WeakQuadruple C.s)
    (k : Fin C.t) (a : Fin C.s) : quarticAt C D q (DeltaXZ C D k a) = 0 := by
  simp only [DeltaXZ, map_sum, map_zsmul]
  simp

@[simp] theorem quarticAt_alphaFreeZ (q : WeakQuadruple C.s)
    (a b : Fin C.s) : quarticAt C D q (alphaFreeZ C D a b) = 0 := by
  simp only [alphaFreeZ, map_sum, map_zsmul]
  simp

@[simp] theorem quarticAt_alphaXZ (q : WeakQuadruple C.s)
    (a b c : Fin C.s) : quarticAt C D q (alphaXZ C D a b c) = 0 := by
  simp only [alphaXZ, map_sum, map_zsmul]
  simp

@[simp] theorem quarticAt_Byy (q : WeakQuadruple C.s) (a : Fin C.s)
    (k : Fin C.t) : quarticAt C D q (Byy C D a k) = 0 := by
  simp only [Byy, map_sum, map_zsmul]
  simp

@[simp] theorem quarticAt_centralK (q : WeakQuadruple C.s) (a : Fin C.s)
    (k : Fin C.t) : quarticAt C D q (centralK C D a k) = 0 := by
  simp only [centralK, map_sum]
  apply Finset.sum_eq_zero
  intro l _
  split
  · rw [map_zsmul]
    simp
  · simp

@[simp] theorem quarticAt_relationI (q : WeakQuadruple C.s) (l : Fin C.r) :
    quarticAt C D q (relationI C D l) = 0 := by
  simp only [relationI, map_sub, map_zsmul]
  simp

theorem quarticAt_relationII (q : WeakQuadruple C.s) (p : StrictPair C.s) :
    quarticAt C D q (relationII C D p) =
      (if q = strictPairToIiij p then
        ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
          ZMod (C.d q.i)) else 0) -
      (if q = strictPairToIjjj p then
        (binomZ (C.d p.j) 3 : ZMod (C.d q.i)) else 0) := by
  classical
  simp only [relationII, map_sub, map_add,
    quarticAt_zsmul_quarticUnit]
  simp only [map_zsmul, quarticAt_cubicUnit, quarticAt_Bmixed,
    quarticAt_alphaFreeZ, quarticAt_alphaXZ, quarticAt_Cxz,
    quarticAt_centralElement, smul_zero, sub_zero, add_zero, zero_add]
  unfold strictPairToIiij strictPairToIjjj
  simp only [Int.cast_mul]

@[simp] theorem quarticAt_relationIII (q : WeakQuadruple C.s)
    (i : Fin C.s) (k : Fin C.t) :
    quarticAt C D q (relationIII C D i k) = 0 := by
  simp only [relationIII, map_sub, map_add, map_zsmul]
  simp

@[simp] theorem quarticAt_relationIV (q : WeakQuadruple C.s)
    (i : Fin C.s) (k : Fin C.t) :
    quarticAt C D q (relationIV C D i k) = 0 := by
  simp only [relationIV, map_sub, map_zsmul]
  simp

theorem quarticAt_relationV (q : WeakQuadruple C.s) (a : WeakTriple C.s) :
    quarticAt C D q (relationV C D a) =
      if q = weakTripleToIijk a then
        (binomZ (C.d a.i) 2 : ZMod (C.d q.i)) else 0 := by
  classical
  simp only [relationV, map_sub, map_add,
    quarticAt_zsmul_quarticUnit]
  simp only [map_zsmul, quarticAt_cubicUnit, quarticAt_Bxxy,
    quarticAt_alphaXZ, quarticAt_centralElement, smul_zero, sub_zero]
  unfold weakTripleToIijk
  simp only [zero_add]

theorem quarticAt_relationVI (q : WeakQuadruple C.s) (a : PrimeTriple C.s) :
    quarticAt C D q (relationVI C D a) =
      if q = primeTripleToIjjk a then
        (binomZ (C.d a.j) 2 : ZMod (C.d q.i)) else 0 := by
  classical
  simp only [relationVI, map_sub, map_add,
    quarticAt_zsmul_quarticUnit]
  simp only [map_zsmul, quarticAt_cubicUnit, quarticAt_Bxxy,
    quarticAt_alphaXZ, smul_zero, sub_zero]
  unfold primeTripleToIjjk
  simp only [zero_add]

theorem quarticAt_relationVII (q : WeakQuadruple C.s)
    (a : DoublePrimeTriple C.s) :
    quarticAt C D q (relationVII C D a) =
      if q = doublePrimeTripleToIjkk a then
        (binomZ (C.d a.k) 2 : ZMod (C.d q.i)) else 0 := by
  classical
  simp only [relationVII, map_sub, map_add,
    quarticAt_zsmul_quarticUnit]
  simp only [map_zsmul, quarticAt_cubicUnit, quarticAt_Bxxy,
    smul_zero, sub_zero]
  unfold doublePrimeTripleToIjkk
  simp only [zero_add]

theorem quartic_relationCombination_formula
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (q : WeakQuadruple C.s) :
    quarticAt C D q (relationCombination C D lambda P) =
      (∑ p : StrictPair C.s, P.u p •
        ((if q = strictPairToIiij p then
            ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
              ZMod (C.d q.i)) else 0) -
          (if q = strictPairToIjjj p then
            (binomZ (C.d p.j) 3 : ZMod (C.d q.i)) else 0))) +
      (∑ a : WeakTriple C.s, P.w a •
        (if q = weakTripleToIijk a then
          (binomZ (C.d a.i) 2 : ZMod (C.d q.i)) else 0)) +
      (∑ a : PrimeTriple C.s, P.w' a •
        (if q = primeTripleToIjjk a then
          (binomZ (C.d a.j) 2 : ZMod (C.d q.i)) else 0)) +
      (∑ a : DoublePrimeTriple C.s, P.w'' a •
        (if q = doublePrimeTripleToIjkk a then
          (binomZ (C.d a.k) 2 : ZMod (C.d q.i)) else 0)) := by
  classical
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, quarticAt_relationI,
    quarticAt_relationII, quarticAt_relationIII, quarticAt_relationIV,
    quarticAt_relationV, quarticAt_relationVI, quarticAt_relationVII,
    smul_zero, Finset.sum_const_zero, zero_add]
  abel

theorem sum_smul_if_eq_of_injective {α β M : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid M] [Module ℤ M]
    (f : α → β) (hf : Function.Injective f) (a : α)
    (c : α → ℤ) (v : α → M) :
    (∑ x, c x • (if f a = f x then v x else 0)) = c a • v a := by
  classical
  simp_rw [smul_ite, smul_zero]
  exact sum_if_eq_of_injective f hf a (fun x => c x • v x)

set_option maxHeartbeats 800000 in
theorem quartic_relationCombination_iiij
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i j : Fin C.s) (hij : i < j) :
    quarticAt C D (WeakQuadruple.iiij i j hij.le)
        (relationCombination C D lambda P) =
      (P.u (StrictPair.mk i j hij) * (C.dRatio i j : ℤ) *
          binomZ (C.d i) 3 +
        P.w (WeakTriple.iij i j hij) * binomZ (C.d i) 2 :
          ZMod (C.d i)) := by
  classical
  let p0 := StrictPair.mk i j hij
  let a0 := WeakTriple.iij i j hij
  let q0 := WeakQuadruple.iiij i j hij.le
  rw [quartic_relationCombination_formula]
  have hII₁ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIiij p then
        ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
          ZMod (C.d q0.i)) else 0)) =
      P.u p0 • (((C.dRatio i j : ℤ) : ZMod (C.d q0.i)) *
        (binomZ (C.d i) 3 : ZMod (C.d q0.i))) := by
    have hq : q0 = strictPairToIiij p0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective strictPairToIiij
      strictPairToIiij_injective p0 P.u
      (fun p => ((C.dRatio p.i p.j : ℤ) : ZMod (C.d q0.i)) *
        (binomZ (C.d p.i) 3 : ZMod (C.d q0.i))) using 1
  have hII₂ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIjjj p then
        (binomZ (C.d p.j) 3 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIjjj p := by
      intro h
      have hk := congrArg WeakQuadruple.k h
      have hl := congrArg WeakQuadruple.l h
      change i = p.j at hk
      change j = p.j at hl
      exact (ne_of_lt hij) (hk.trans hl.symm)
    simp [hne]
  have hV : (∑ a : WeakTriple C.s, P.w a •
      (if q0 = weakTripleToIijk a then
        (binomZ (C.d a.i) 2 : ZMod (C.d q0.i)) else 0)) =
      P.w a0 • (binomZ (C.d i) 2 : ZMod (C.d q0.i)) := by
    have hq : q0 = weakTripleToIijk a0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective weakTripleToIijk
      weakTripleToIijk_injective a0 P.w
      (fun a => (binomZ (C.d a.i) 2 : ZMod (C.d q0.i))) using 1
  have hVI : (∑ a : PrimeTriple C.s, P.w' a •
      (if q0 = primeTripleToIjjk a then
        (binomZ (C.d a.j) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ primeTripleToIjjk a := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change i = a.i at hi
      change i = a.j at hj
      exact (ne_of_lt a.2.1) (hi.symm.trans hj)
    simp [hne]
  have hVII : (∑ a : DoublePrimeTriple C.s, P.w'' a •
      (if q0 = doublePrimeTripleToIjkk a then
        (binomZ (C.d a.k) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ doublePrimeTripleToIjkk a := by
      intro h
      have hk := congrArg WeakQuadruple.k h
      have hl := congrArg WeakQuadruple.l h
      change i = a.k at hk
      change j = a.k at hl
      exact (ne_of_lt hij) (hk.trans hl.symm)
    simp [hne]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  change _ = (_ : ZMod (C.d q0.i))
  rw [hII₁, hII₂, hV, hVI, hVII]
  dsimp [p0, a0, q0]
  simp only [sub_zero, add_zero, 
    Int.cast_natCast]
  ring

set_option maxHeartbeats 800000 in
theorem quartic_relationCombination_iijj
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i j : Fin C.s) (hij : i < j) :
    quarticAt C D (WeakQuadruple.iijj i j hij.le)
        (relationCombination C D lambda P) =
      (P.w (WeakTriple.ijj i j hij) * binomZ (C.d i) 2 +
        P.w'' (DoublePrimeTriple.iij i j hij) * binomZ (C.d j) 2 :
          ZMod (C.d i)) := by
  classical
  let a0 := WeakTriple.ijj i j hij
  let b0 := DoublePrimeTriple.iij i j hij
  let q0 := WeakQuadruple.iijj i j hij.le
  rw [quartic_relationCombination_formula]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hII₁ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIiij p then
        ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
          ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIiij p := by
      intro h
      have hk := congrArg WeakQuadruple.k h
      have hl := congrArg WeakQuadruple.l h
      change j = p.i at hk
      change j = p.j at hl
      exact (ne_of_lt p.2) (hk.symm.trans hl)
    simp [hne]
  have hII₂ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIjjj p then
        (binomZ (C.d p.j) 3 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIjjj p := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change i = p.j at hj
      change j = p.j at hk
      exact (ne_of_lt hij) (hj.trans hk.symm)
    simp [hne]
  have hV : (∑ a : WeakTriple C.s, P.w a •
      (if q0 = weakTripleToIijk a then
        (binomZ (C.d a.i) 2 : ZMod (C.d q0.i)) else 0)) =
      P.w a0 • (binomZ (C.d i) 2 : ZMod (C.d q0.i)) := by
    have hq : q0 = weakTripleToIijk a0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective weakTripleToIijk
      weakTripleToIijk_injective a0 P.w
      (fun a => (binomZ (C.d a.i) 2 : ZMod (C.d q0.i))) using 1
  have hVI : (∑ a : PrimeTriple C.s, P.w' a •
      (if q0 = primeTripleToIjjk a then
        (binomZ (C.d a.j) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ primeTripleToIjjk a := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change i = a.j at hj
      change j = a.j at hk
      exact (ne_of_lt hij) (hj.trans hk.symm)
    simp [hne]
  have hVII : (∑ a : DoublePrimeTriple C.s, P.w'' a •
      (if q0 = doublePrimeTripleToIjkk a then
        (binomZ (C.d a.k) 2 : ZMod (C.d q0.i)) else 0)) =
      P.w'' b0 • (binomZ (C.d j) 2 : ZMod (C.d q0.i)) := by
    have hq : q0 = doublePrimeTripleToIjkk b0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective doublePrimeTripleToIjkk
      doublePrimeTripleToIjkk_injective b0 P.w''
      (fun a => (binomZ (C.d a.k) 2 : ZMod (C.d q0.i))) using 1
  change _ = (_ : ZMod (C.d q0.i))
  rw [hII₁, hII₂, hV, hVI, hVII]
  dsimp [a0, b0, q0]
  simp only [zero_sub, add_zero, 
    ]
  ring

set_option maxHeartbeats 800000 in
theorem quartic_relationCombination_ijjj
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i j : Fin C.s) (hij : i < j) :
    quarticAt C D (WeakQuadruple.ijjj i j hij.le)
        (relationCombination C D lambda P) =
      (-P.u (StrictPair.mk i j hij) * binomZ (C.d j) 3 +
        P.w' (PrimeTriple.ijj i j hij) * binomZ (C.d j) 2 :
          ZMod (C.d i)) := by
  classical
  let p0 := StrictPair.mk i j hij
  let a0 := PrimeTriple.ijj i j hij
  let q0 := WeakQuadruple.ijjj i j hij.le
  rw [quartic_relationCombination_formula]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hII₁ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIiij p then
        ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
          ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIiij p := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change i = p.i at hi
      change j = p.i at hj
      exact (ne_of_lt hij) (hi.trans hj.symm)
    simp [hne]
  have hII₂ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIjjj p then
        (binomZ (C.d p.j) 3 : ZMod (C.d q0.i)) else 0)) =
      P.u p0 • (binomZ (C.d j) 3 : ZMod (C.d q0.i)) := by
    have hq : q0 = strictPairToIjjj p0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective strictPairToIjjj
      strictPairToIjjj_injective p0 P.u
      (fun p => (binomZ (C.d p.j) 3 : ZMod (C.d q0.i))) using 1
  have hV : (∑ a : WeakTriple C.s, P.w a •
      (if q0 = weakTripleToIijk a then
        (binomZ (C.d a.i) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ weakTripleToIijk a := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change i = a.i at hi
      change j = a.i at hj
      exact (ne_of_lt hij) (hi.trans hj.symm)
    simp [hne]
  have hVI : (∑ a : PrimeTriple C.s, P.w' a •
      (if q0 = primeTripleToIjjk a then
        (binomZ (C.d a.j) 2 : ZMod (C.d q0.i)) else 0)) =
      P.w' a0 • (binomZ (C.d j) 2 : ZMod (C.d q0.i)) := by
    have hq : q0 = primeTripleToIjjk a0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective primeTripleToIjjk
      primeTripleToIjjk_injective a0 P.w'
      (fun a => (binomZ (C.d a.j) 2 : ZMod (C.d q0.i))) using 1
  have hVII : (∑ a : DoublePrimeTriple C.s, P.w'' a •
      (if q0 = doublePrimeTripleToIjkk a then
        (binomZ (C.d a.k) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ doublePrimeTripleToIjkk a := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change j = a.j at hj
      change j = a.k at hk
      exact (ne_of_lt a.2.2) (hj.symm.trans hk)
    simp [hne]
  change _ = (_ : ZMod (C.d q0.i))
  rw [hII₁, hII₂, hV, hVI, hVII]
  dsimp [p0, a0, q0]
  simp only [zero_sub, add_zero, 
    ]
  ring

set_option maxHeartbeats 800000 in
theorem quartic_relationCombination_iijk
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (q : StrictTriple C.s) :
    quarticAt C D
        (WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2.le)
        (relationCombination C D lambda P) =
      (P.w (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2.le) *
        binomZ (C.d q.i) 2 : ZMod (C.d q.i)) := by
  classical
  let a0 := WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2.le
  let q0 := WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2.le
  rw [quartic_relationCombination_formula]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hII₁ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIiij p then
        ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
          ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIiij p := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change q.i = p.i at hj
      change q.j = p.i at hk
      exact (ne_of_lt q.2.1) (hj.trans hk.symm)
    simp [hne]
  have hII₂ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIjjj p then
        (binomZ (C.d p.j) 3 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIjjj p := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change q.i = p.j at hj
      change q.j = p.j at hk
      exact (ne_of_lt q.2.1) (hj.trans hk.symm)
    simp [hne]
  have hV : (∑ a : WeakTriple C.s, P.w a •
      (if q0 = weakTripleToIijk a then
        (binomZ (C.d a.i) 2 : ZMod (C.d q0.i)) else 0)) =
      P.w a0 • (binomZ (C.d q.i) 2 : ZMod (C.d q0.i)) := by
    have hq : q0 = weakTripleToIijk a0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective weakTripleToIijk
      weakTripleToIijk_injective a0 P.w
      (fun a => (binomZ (C.d a.i) 2 : ZMod (C.d q0.i))) using 1
  have hVI : (∑ a : PrimeTriple C.s, P.w' a •
      (if q0 = primeTripleToIjjk a then
        (binomZ (C.d a.j) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ primeTripleToIjjk a := by
      intro h
      have hk := congrArg WeakQuadruple.k h
      have hl := congrArg WeakQuadruple.l h
      change q.j = a.j at hk
      change q.k = a.k at hl
      have hj := congrArg WeakQuadruple.j h
      change q.i = a.j at hj
      exact (ne_of_lt q.2.1) (hj.trans hk.symm)
    simp [hne]
  have hVII : (∑ a : DoublePrimeTriple C.s, P.w'' a •
      (if q0 = doublePrimeTripleToIjkk a then
        (binomZ (C.d a.k) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ doublePrimeTripleToIjkk a := by
      intro h
      have hk := congrArg WeakQuadruple.k h
      have hl := congrArg WeakQuadruple.l h
      change q.j = a.k at hk
      change q.k = a.k at hl
      exact (ne_of_lt q.2.2) (hk.trans hl.symm)
    simp [hne]
  change _ = (_ : ZMod (C.d q0.i))
  rw [hII₁, hII₂, hV, hVI, hVII]
  dsimp [a0, q0]
  simp only [zero_sub, add_zero, 
    ]
  ring

set_option maxHeartbeats 800000 in
theorem quartic_relationCombination_ijjk
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (q : StrictTriple C.s) :
    quarticAt C D
        (WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2.le)
        (relationCombination C D lambda P) =
      (P.w' (PrimeTriple.mk q.i q.j q.k q.2.1 q.2.2.le) *
        binomZ (C.d q.j) 2 : ZMod (C.d q.i)) := by
  classical
  let a0 := PrimeTriple.mk q.i q.j q.k q.2.1 q.2.2.le
  let q0 := WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2.le
  rw [quartic_relationCombination_formula]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hII₁ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIiij p then
        ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
          ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIiij p := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change q.j = p.i at hj
      change q.j = p.i at hk
      have hi := congrArg WeakQuadruple.i h
      change q.i = p.i at hi
      exact (ne_of_lt q.2.1) (hi.trans hj.symm)
    simp [hne]
  have hII₂ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIjjj p then
        (binomZ (C.d p.j) 3 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIjjj p := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change q.i = p.i at hi
      change q.j = p.j at hj
      have hk := congrArg WeakQuadruple.k h
      change q.j = p.j at hk
      have hl := congrArg WeakQuadruple.l h
      change q.k = p.j at hl
      exact (ne_of_lt q.2.2) (hk.trans hl.symm)
    simp [hne]
  have hV : (∑ a : WeakTriple C.s, P.w a •
      (if q0 = weakTripleToIijk a then
        (binomZ (C.d a.i) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ weakTripleToIijk a := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change q.i = a.i at hi
      change q.j = a.i at hj
      exact (ne_of_lt q.2.1) (hi.trans hj.symm)
    simp [hne]
  have hVI : (∑ a : PrimeTriple C.s, P.w' a •
      (if q0 = primeTripleToIjjk a then
        (binomZ (C.d a.j) 2 : ZMod (C.d q0.i)) else 0)) =
      P.w' a0 • (binomZ (C.d q.j) 2 : ZMod (C.d q0.i)) := by
    have hq : q0 = primeTripleToIjjk a0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective primeTripleToIjjk
      primeTripleToIjjk_injective a0 P.w'
      (fun a => (binomZ (C.d a.j) 2 : ZMod (C.d q0.i))) using 1
  have hVII : (∑ a : DoublePrimeTriple C.s, P.w'' a •
      (if q0 = doublePrimeTripleToIjkk a then
        (binomZ (C.d a.k) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ doublePrimeTripleToIjkk a := by
      intro h
      have hk := congrArg WeakQuadruple.k h
      have hl := congrArg WeakQuadruple.l h
      change q.j = a.k at hk
      change q.k = a.k at hl
      exact (ne_of_lt q.2.2) (hk.trans hl.symm)
    simp [hne]
  change _ = (_ : ZMod (C.d q0.i))
  rw [hII₁, hII₂, hV, hVI, hVII]
  dsimp [a0, q0]
  simp only [zero_sub, add_zero, 
    ]
  ring

set_option maxHeartbeats 800000 in
theorem quartic_relationCombination_ijkk
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (q : StrictTriple C.s) :
    quarticAt C D
        (WeakQuadruple.ijkk q.i q.j q.k q.2.1.le q.2.2.le)
        (relationCombination C D lambda P) =
      (P.w'' (DoublePrimeTriple.mk q.i q.j q.k q.2.1.le q.2.2) *
        binomZ (C.d q.k) 2 : ZMod (C.d q.i)) := by
  classical
  let a0 := DoublePrimeTriple.mk q.i q.j q.k q.2.1.le q.2.2
  let q0 := WeakQuadruple.ijkk q.i q.j q.k q.2.1.le q.2.2.le
  rw [quartic_relationCombination_formula]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hII₁ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIiij p then
        ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
          ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIiij p := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change q.i = p.i at hi
      change q.j = p.i at hj
      exact (ne_of_lt q.2.1) (hi.trans hj.symm)
    simp [hne]
  have hII₂ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIjjj p then
        (binomZ (C.d p.j) 3 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIjjj p := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change q.i = p.i at hi
      change q.j = p.j at hj
      have hk := congrArg WeakQuadruple.k h
      change q.k = p.j at hk
      exact (ne_of_lt q.2.2) (hj.trans hk.symm)
    simp [hne]
  have hV : (∑ a : WeakTriple C.s, P.w a •
      (if q0 = weakTripleToIijk a then
        (binomZ (C.d a.i) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ weakTripleToIijk a := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change q.i = a.i at hi
      change q.j = a.i at hj
      exact (ne_of_lt q.2.1) (hi.trans hj.symm)
    simp [hne]
  have hVI : (∑ a : PrimeTriple C.s, P.w' a •
      (if q0 = primeTripleToIjjk a then
        (binomZ (C.d a.j) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ primeTripleToIjjk a := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change q.j = a.j at hj
      change q.k = a.j at hk
      exact (ne_of_lt q.2.2) (hj.trans hk.symm)
    simp [hne]
  have hVII : (∑ a : DoublePrimeTriple C.s, P.w'' a •
      (if q0 = doublePrimeTripleToIjkk a then
        (binomZ (C.d a.k) 2 : ZMod (C.d q0.i)) else 0)) =
      P.w'' a0 • (binomZ (C.d q.k) 2 : ZMod (C.d q0.i)) := by
    have hq : q0 = doublePrimeTripleToIjkk a0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective doublePrimeTripleToIjkk
      doublePrimeTripleToIjkk_injective a0 P.w''
      (fun a => (binomZ (C.d a.k) 2 : ZMod (C.d q0.i))) using 1
  change _ = (_ : ZMod (C.d q0.i))
  rw [hII₁, hII₂, hV, hVI, hVII]
  dsimp [a0, q0]
  simp only [zero_sub, add_zero, 
    ]
  ring

set_option maxHeartbeats 800000 in
theorem quartic_relationCombination_iiii
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t) (i : Fin C.s) :
    quarticAt C D (WeakQuadruple.mk i i i i le_rfl le_rfl le_rfl)
        (relationCombination C D lambda P) =
      (P.w (WeakTriple.iii i) * binomZ (C.d i) 2 : ZMod (C.d i)) := by
  classical
  let a0 := WeakTriple.iii i
  let q0 := WeakQuadruple.mk i i i i le_rfl le_rfl le_rfl
  rw [quartic_relationCombination_formula]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hII₁ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIiij p then
        ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
          ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIiij p := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hl := congrArg WeakQuadruple.l h
      change i = p.i at hi
      change i = p.j at hl
      exact (ne_of_lt p.2) (hi.symm.trans hl)
    simp [hne]
  have hII₂ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIjjj p then
        (binomZ (C.d p.j) 3 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIjjj p := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change i = p.i at hi
      change i = p.j at hj
      exact (ne_of_lt p.2) (hi.symm.trans hj)
    simp [hne]
  have hV : (∑ a : WeakTriple C.s, P.w a •
      (if q0 = weakTripleToIijk a then
        (binomZ (C.d a.i) 2 : ZMod (C.d q0.i)) else 0)) =
      P.w a0 • (binomZ (C.d i) 2 : ZMod (C.d q0.i)) := by
    have hq : q0 = weakTripleToIijk a0 := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective weakTripleToIijk
      weakTripleToIijk_injective a0 P.w
      (fun a => (binomZ (C.d a.i) 2 : ZMod (C.d q0.i))) using 1
  have hVI : (∑ a : PrimeTriple C.s, P.w' a •
      (if q0 = primeTripleToIjjk a then
        (binomZ (C.d a.j) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ primeTripleToIjjk a := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change i = a.i at hi
      change i = a.j at hj
      exact (ne_of_lt a.2.1) (hi.symm.trans hj)
    simp [hne]
  have hVII : (∑ a : DoublePrimeTriple C.s, P.w'' a •
      (if q0 = doublePrimeTripleToIjkk a then
        (binomZ (C.d a.k) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ doublePrimeTripleToIjkk a := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change i = a.j at hj
      change i = a.k at hk
      exact (ne_of_lt a.2.2) (hj.symm.trans hk)
    simp [hne]
  change _ = (_ : ZMod (C.d q0.i))
  rw [hII₁, hII₂, hV, hVI, hVII]
  dsimp [a0, q0]
  simp only [zero_sub, add_zero, 
    ]
  ring

set_option maxHeartbeats 800000 in
theorem quartic_relationCombination_distinct
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i j k l : Fin C.s) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    quarticAt C D
        (WeakQuadruple.mk i j k l hij.le hjk.le hkl.le)
        (relationCombination C D lambda P) = 0 := by
  classical
  let q0 := WeakQuadruple.mk i j k l hij.le hjk.le hkl.le
  rw [quartic_relationCombination_formula]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hII₁ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIiij p then
        ((C.dRatio p.i p.j : ℤ) * binomZ (C.d p.i) 3 :
          ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIiij p := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change i = p.i at hi
      change j = p.i at hj
      exact (ne_of_lt hij) (hi.trans hj.symm)
    simp [hne]
  have hII₂ : (∑ p : StrictPair C.s, P.u p •
      (if q0 = strictPairToIjjj p then
        (binomZ (C.d p.j) 3 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hne : q0 ≠ strictPairToIjjj p := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change j = p.j at hj
      change k = p.j at hk
      exact (ne_of_lt hjk) (hj.trans hk.symm)
    simp [hne]
  have hV : (∑ a : WeakTriple C.s, P.w a •
      (if q0 = weakTripleToIijk a then
        (binomZ (C.d a.i) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ weakTripleToIijk a := by
      intro h
      have hi := congrArg WeakQuadruple.i h
      have hj := congrArg WeakQuadruple.j h
      change i = a.i at hi
      change j = a.i at hj
      exact (ne_of_lt hij) (hi.trans hj.symm)
    simp [hne]
  have hVI : (∑ a : PrimeTriple C.s, P.w' a •
      (if q0 = primeTripleToIjjk a then
        (binomZ (C.d a.j) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ primeTripleToIjjk a := by
      intro h
      have hj := congrArg WeakQuadruple.j h
      have hk := congrArg WeakQuadruple.k h
      change j = a.j at hj
      change k = a.j at hk
      exact (ne_of_lt hjk) (hj.trans hk.symm)
    simp [hne]
  have hVII : (∑ a : DoublePrimeTriple C.s, P.w'' a •
      (if q0 = doublePrimeTripleToIjkk a then
        (binomZ (C.d a.k) 2 : ZMod (C.d q0.i)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have hne : q0 ≠ doublePrimeTripleToIjkk a := by
      intro h
      have hk := congrArg WeakQuadruple.k h
      have hl := congrArg WeakQuadruple.l h
      change k = a.k at hk
      change l = a.k at hl
      exact (ne_of_lt hkl) (hk.trans hl.symm)
    simp [hne]
  rw [hII₁, hII₂, hV, hVI, hVII]
  simp

/-! ## XXY coordinates (T11--T12) -/

def weakTriplePair {n : ℕ} (q : WeakTriple n) : WeakPair n :=
  WeakPair.mk q.j q.k q.2.2

def primeTriplePair {n : ℕ} (q : PrimeTriple n) : WeakPair n :=
  WeakPair.mk q.i q.k (q.2.1.le.trans q.2.2)

def doublePrimeTriplePair {n : ℕ} (q : DoublePrimeTriple n) : WeakPair n :=
  WeakPair.mk q.i q.j q.2.1

theorem xxyAt_xxyUnit_of_ne (p a : WeakPair C.s) (k b : Fin C.t)
    (h : (p, k) ≠ (a, b)) :
    xxyAt C D p k (CoordinateModule.xxyUnit C D a b) = 0 := by
  by_cases hpa : p = a
  · subst a
    have hkb : k ≠ b := fun e => h (by simp [e])
    change (Pi.single
      (M := fun x : WeakPair C.s =>
        (y : Fin C.t) → ZMod (Nat.gcd (C.d x.i) (C.e y))) p
      (Pi.single
        (M := fun y : Fin C.t => ZMod (Nat.gcd (C.d p.i) (C.e y))) b
        (1 : ZMod (Nat.gcd (C.d p.i) (C.e b))))) p k = 0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hkb]
  · change (Pi.single
      (M := fun x : WeakPair C.s =>
        (y : Fin C.t) → ZMod (Nat.gcd (C.d x.i) (C.e y))) a
      (Pi.single
        (M := fun y : Fin C.t => ZMod (Nat.gcd (C.d a.i) (C.e y))) b
        (1 : ZMod (Nat.gcd (C.d a.i) (C.e b))))) p k = 0
    rw [Pi.single_eq_of_ne hpa]
    rfl

theorem xxyAt_zsmul_xxyUnit (p a : WeakPair C.s) (k b : Fin C.t) (n : ℤ) :
    xxyAt C D p k (n • CoordinateModule.xxyUnit C D a b) =
      if (p, k) = (a, b) then
        (n : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0 := by
  rw [map_zsmul]
  by_cases h : (p, k) = (a, b)
  · have hp := congrArg Prod.fst h
    have hk := congrArg Prod.snd h
    change p = a at hp
    change k = b at hk
    subst a
    subst b
    rw [xxyAt_xxyUnit_self]
    simp
  · rw [xxyAt_xxyUnit_of_ne C D p a k b h]
    simp [h]

theorem xxyAt_Bxxy (p : WeakPair C.s) (k : Fin C.t)
    (a : Fin C.s) (b : WeakPair C.s) :
    xxyAt C D p k (Bxxy C D a b) =
      if p = b then (C.b a k : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0 := by
  classical
  simp only [Bxxy, map_sum, xxyAt_zsmul_xxyUnit]
  by_cases hpb : p = b
  · subst b
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      have hne : (p, k) ≠ (p, l) := by simp [Ne.symm hl]
      simp [hne]
    · simp
  · simp only [if_neg hpb]
    apply Finset.sum_eq_zero
    intro l _
    have hne : (p, k) ≠ (b, l) := fun e => hpb (congrArg Prod.fst e)
    simp [hne]

@[simp] theorem xxyAt_Bmixed (p : WeakPair C.s) (k : Fin C.t)
    (a b : Fin C.s) : xxyAt C D p k (Bmixed C D a b) = 0 := by
  simp only [Bmixed, map_sum, map_zsmul]
  simp

@[simp] theorem xxyAt_Cxz (p : WeakPair C.s) (k : Fin C.t)
    (a b : Fin C.s) : xxyAt C D p k (Cxz C D a b) = 0 := by
  simp only [Cxz, map_sum, map_zsmul]
  simp

@[simp] theorem xxyAt_DeltaXZ (p : WeakPair C.s) (k b : Fin C.t)
    (a : Fin C.s) : xxyAt C D p k (DeltaXZ C D b a) = 0 := by
  simp only [DeltaXZ, map_sum, map_zsmul]
  simp

@[simp] theorem xxyAt_alphaFreeZ (p : WeakPair C.s) (k : Fin C.t)
    (a b : Fin C.s) : xxyAt C D p k (alphaFreeZ C D a b) = 0 := by
  simp only [alphaFreeZ, map_sum, map_zsmul]
  simp

@[simp] theorem xxyAt_alphaXZ (p : WeakPair C.s) (k : Fin C.t)
    (a b c : Fin C.s) : xxyAt C D p k (alphaXZ C D a b c) = 0 := by
  simp only [alphaXZ, map_sum, map_zsmul]
  simp

@[simp] theorem xxyAt_Byy (p : WeakPair C.s) (k : Fin C.t)
    (a : Fin C.s) (b : Fin C.t) : xxyAt C D p k (Byy C D a b) = 0 := by
  simp only [Byy, map_sum, map_zsmul]
  simp

@[simp] theorem xxyAt_centralK (p : WeakPair C.s) (k : Fin C.t)
    (a : Fin C.s) (b : Fin C.t) : xxyAt C D p k (centralK C D a b) = 0 := by
  simp only [centralK, map_sum]
  apply Finset.sum_eq_zero
  intro l _
  split
  · rw [map_zsmul]
    simp
  · simp

@[simp] theorem xxyAt_relationI (p : WeakPair C.s) (k : Fin C.t)
    (l : Fin C.r) : xxyAt C D p k (relationI C D l) = 0 := by
  simp only [relationI, map_sub, map_zsmul]
  simp

@[simp] theorem xxyAt_relationII (p : WeakPair C.s) (k : Fin C.t)
    (a : StrictPair C.s) : xxyAt C D p k (relationII C D a) = 0 := by
  simp only [relationII, map_sub, map_add, map_zsmul]
  simp only [xxyAt_cubicUnit, xxyAt_Bmixed, xxyAt_alphaFreeZ,
    xxyAt_quarticUnit, xxyAt_alphaXZ, xxyAt_Cxz,
    xxyAt_centralElement, smul_zero, sub_zero, add_zero]

theorem xxyAt_relationIII (p : WeakPair C.s) (k : Fin C.t)
    (a : Fin C.s) (b : Fin C.t) :
    xxyAt C D p k (relationIII C D a b) =
      if (p, k) = (WeakPair.ii a, b) then
        (binomZ (C.d a) 2 : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0 := by
  classical
  simp only [relationIII, map_sub, map_add,
    xxyAt_zsmul_xxyUnit]
  simp only [map_zsmul, xxyAt_mixedUnit, xxyAt_Byy,
    xxyAt_centralK, smul_zero, sub_zero, zero_add]

@[simp] theorem xxyAt_relationIV (p : WeakPair C.s) (k : Fin C.t)
    (a : Fin C.s) (b : Fin C.t) : xxyAt C D p k (relationIV C D a b) = 0 := by
  simp only [relationIV, map_sub, map_zsmul]
  simp

theorem xxyAt_relationV (p : WeakPair C.s) (k : Fin C.t)
    (q : WeakTriple C.s) :
    xxyAt C D p k (relationV C D q) =
      -(if p = weakTriplePair q then
        (C.b q.i k : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0) := by
  classical
  simp only [relationV, map_sub, map_add, map_zsmul, xxyAt_Bxxy]
  simp only [xxyAt_cubicUnit, xxyAt_quarticUnit, xxyAt_alphaXZ,
    xxyAt_centralElement, smul_zero, sub_zero, zero_add]
  unfold weakTriplePair
  simp only [zero_sub]

theorem xxyAt_relationVI (p : WeakPair C.s) (k : Fin C.t)
    (q : PrimeTriple C.s) :
    xxyAt C D p k (relationVI C D q) =
      -(if p = primeTriplePair q then
        (C.b q.j k : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0) := by
  classical
  simp only [relationVI, map_sub, map_add, map_zsmul, xxyAt_Bxxy]
  simp only [xxyAt_cubicUnit, xxyAt_quarticUnit, xxyAt_alphaXZ,
    smul_zero, sub_zero, zero_add]
  unfold primeTriplePair
  simp only [zero_sub]

theorem xxyAt_relationVII (p : WeakPair C.s) (k : Fin C.t)
    (q : DoublePrimeTriple C.s) :
    xxyAt C D p k (relationVII C D q) =
      -(if p = doublePrimeTriplePair q then
        (C.b q.k k : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0) := by
  classical
  simp only [relationVII, map_sub, map_add, map_zsmul, xxyAt_Bxxy]
  simp only [xxyAt_cubicUnit, xxyAt_quarticUnit, smul_zero, 
    zero_add]
  unfold doublePrimeTriplePair
  simp only [zero_sub]

theorem xxy_relationCombination_formula
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (p : WeakPair C.s) (k : Fin C.t) :
    xxyAt C D p k (relationCombination C D lambda P) =
      (∑ x : Fin C.s × Fin C.t, P.v x.1 x.2 •
        (if (p, k) = (WeakPair.ii x.1, x.2) then
          (binomZ (C.d x.1) 2 : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0)) -
      (∑ q : WeakTriple C.s, P.w q •
        (if p = weakTriplePair q then
          (C.b q.i k : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0)) -
      (∑ q : PrimeTriple C.s, P.w' q •
        (if p = primeTriplePair q then
          (C.b q.j k : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0)) -
      (∑ q : DoublePrimeTriple C.s, P.w'' q •
        (if p = doublePrimeTriplePair q then
          (C.b q.k k : ZMod (Nat.gcd (C.d p.i) (C.e k))) else 0)) := by
  classical
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, xxyAt_relationI,
    xxyAt_relationII, xxyAt_relationIII, xxyAt_relationIV,
    xxyAt_relationV, xxyAt_relationVI, xxyAt_relationVII,
    smul_zero, Finset.sum_const_zero, zero_add, smul_neg,
    Finset.sum_neg_distrib]
  abel

theorem sum_weakTriplePair_ii {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (F : WeakTriple n → M) :
    (∑ q : WeakTriple n, if WeakPair.ii i = weakTriplePair q then F q else 0) =
      ∑ h : Fin n, if hhi : h ≤ i then
        F (WeakTriple.hii h i hhi) else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype, sum_dite_eq_sum_subtype]
  let e : {q : WeakTriple n // WeakPair.ii i = weakTriplePair q} ≃
      {h : Fin n // h ≤ i} := {
    toFun := fun q => ⟨q.1.i, by
      have hj := congrArg WeakPair.i q.2
      change i = q.1.j at hj
      exact q.1.2.1.trans_eq hj.symm⟩
    invFun := fun h => ⟨WeakTriple.hii h i h.2, rfl⟩
    left_inv := fun q => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact congrArg WeakPair.i q.2
        · exact congrArg WeakPair.j q.2
    right_inv := fun h => by rfl }
  apply Fintype.sum_equiv e
  intro q
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact (congrArg WeakPair.i q.2).symm
    · exact (congrArg WeakPair.j q.2).symm

theorem sum_doublePrimeTriplePair_ii {n : ℕ} {M : Type*}
    [AddCommMonoid M] (i : Fin n) (F : DoublePrimeTriple n → M) :
    (∑ q : DoublePrimeTriple n,
      if WeakPair.ii i = doublePrimeTriplePair q then F q else 0) =
      ∑ h : Fin n, if hih : i < h then
        F (DoublePrimeTriple.iih i h hih) else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype, sum_dite_eq_sum_subtype]
  let e : {q : DoublePrimeTriple n //
      WeakPair.ii i = doublePrimeTriplePair q} ≃ {h : Fin n // i < h} := {
    toFun := fun q => ⟨q.1.k, by
      have hj := congrArg WeakPair.j q.2
      change i = q.1.j at hj
      exact hj.trans_lt q.1.2.2⟩
    invFun := fun h => ⟨DoublePrimeTriple.iih i h h.2, rfl⟩
    left_inv := fun q => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg WeakPair.i q.2
      · apply Prod.ext
        · exact congrArg WeakPair.j q.2
        · rfl
    right_inv := fun h => by rfl }
  apply Fintype.sum_equiv e
  intro q
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg WeakPair.i q.2).symm
  · apply Prod.ext
    · exact (congrArg WeakPair.j q.2).symm
    · rfl

theorem sum_weakTriplePair_ij {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Fin n) (hij : i < j) (F : WeakTriple n → M) :
    (∑ q : WeakTriple n,
      if WeakPair.mk i j hij.le = weakTriplePair q then F q else 0) =
      ∑ h : Fin n, if hhi : h ≤ i then
        F (WeakTriple.mk h i j hhi hij.le) else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype, sum_dite_eq_sum_subtype]
  let e : {q : WeakTriple n //
      WeakPair.mk i j hij.le = weakTriplePair q} ≃ {h : Fin n // h ≤ i} := {
    toFun := fun q => ⟨q.1.i, by
      have hj := congrArg WeakPair.i q.2
      change i = q.1.j at hj
      exact q.1.2.1.trans_eq hj.symm⟩
    invFun := fun h => ⟨WeakTriple.mk h i j h.2 hij.le, rfl⟩
    left_inv := fun q => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact congrArg WeakPair.i q.2
        · exact congrArg WeakPair.j q.2
    right_inv := fun h => by rfl }
  apply Fintype.sum_equiv e
  intro q
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact (congrArg WeakPair.i q.2).symm
    · exact (congrArg WeakPair.j q.2).symm

theorem sum_primeTriplePair_ij {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Fin n) (hij : i < j) (F : PrimeTriple n → M) :
    (∑ q : PrimeTriple n,
      if WeakPair.mk i j hij.le = primeTriplePair q then F q else 0) =
      ∑ h : Fin n, if h₁ : i < h then if h₂ : h ≤ j then
        F (PrimeTriple.mk i h j h₁ h₂) else 0 else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype]
  rw [sum_dite_eq_sum_subtype]
  let e : {q : PrimeTriple n //
      WeakPair.mk i j hij.le = primeTriplePair q} ≃
      {h : {x : Fin n // i < x} // h.1 ≤ j} := {
    toFun := fun q => ⟨⟨q.1.j, by
      have hi := congrArg WeakPair.i q.2
      change i = q.1.i at hi
      exact hi.trans_lt q.1.2.1⟩, by
      have hk := congrArg WeakPair.j q.2
      change j = q.1.k at hk
      exact q.1.2.2.trans_eq hk.symm⟩
    invFun := fun h => ⟨PrimeTriple.mk i h.1 j h.1.2 h.2, rfl⟩
    left_inv := fun q => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg WeakPair.i q.2
      · apply Prod.ext
        · rfl
        · exact congrArg WeakPair.j q.2
    right_inv := fun h => by rfl }
  rw [sum_dite_eq_sum_subtype]
  apply Fintype.sum_equiv e
  intro q
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg WeakPair.i q.2).symm
  · apply Prod.ext
    · rfl
    · exact (congrArg WeakPair.j q.2).symm

theorem sum_doublePrimeTriplePair_ij {n : ℕ} {M : Type*}
    [AddCommMonoid M] (i j : Fin n) (hij : i < j)
    (F : DoublePrimeTriple n → M) :
    (∑ q : DoublePrimeTriple n,
      if WeakPair.mk i j hij.le = doublePrimeTriplePair q then F q else 0) =
      ∑ h : Fin n, if hjh : j < h then
        F (DoublePrimeTriple.mk i j h hij.le hjh) else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype, sum_dite_eq_sum_subtype]
  let e : {q : DoublePrimeTriple n //
      WeakPair.mk i j hij.le = doublePrimeTriplePair q} ≃ {h : Fin n // j < h} := {
    toFun := fun q => ⟨q.1.k, by
      have hj := congrArg WeakPair.j q.2
      change j = q.1.j at hj
      exact hj.trans_lt q.1.2.2⟩
    invFun := fun h => ⟨DoublePrimeTriple.mk i j h hij.le h.2, rfl⟩
    left_inv := fun q => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg WeakPair.i q.2
      · apply Prod.ext
        · exact congrArg WeakPair.j q.2
        · rfl
    right_inv := fun h => by rfl }
  apply Fintype.sum_equiv e
  intro q
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg WeakPair.i q.2).symm
  · apply Prod.ext
    · exact (congrArg WeakPair.j q.2).symm
    · rfl

def diagonalXxyLabel {s t : ℕ} (x : Fin s × Fin t) :
    WeakPair s × Fin t := (WeakPair.ii x.1, x.2)

theorem diagonalXxyLabel_injective {s t : ℕ} :
    Function.Injective (@diagonalXxyLabel s t) := by
  intro x y h
  have hfirst : x.1 = y.1 := congrArg
    (fun z : WeakPair s × Fin t => WeakPair.i z.1) h
  have hsecond : x.2 = y.2 := congrArg
    (fun z : WeakPair s × Fin t => z.2) h
  exact Prod.ext hfirst hsecond

theorem sum_dite_zmod_smul_cast {α : Type*} [Fintype α]
    (m : ℕ) (p : α → Prop) [DecidablePred p]
    (c b : (x : α) → p x → ℤ) :
    (∑ x, if h : p x then c x h • (b x h : ZMod m) else 0) =
      ((∑ x, if h : p x then c x h * b x h else 0 : ℤ) : ZMod m) := by
  classical
  simp only [Int.cast_sum, apply_dite, Int.cast_zero]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p x
  · simp only [dif_pos h, Int.cast_mul]
    ring
  · simp [h]

set_option maxHeartbeats 800000 in
theorem xxy_relationCombination_repeated
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i : Fin C.s) (k : Fin C.t) :
    xxyAt C D (WeakPair.ii i) k (relationCombination C D lambda P) =
      (P.v i k * binomZ (C.d i) 2 -
        (∑ h : Fin C.s, if hhi : h ≤ i then
          P.w (WeakTriple.hii h i hhi) * C.b h k else 0) -
        (∑ h : Fin C.s, if hih : i < h then
          P.w'' (DoublePrimeTriple.iih i h hih) * C.b h k else 0) :
          ZMod (Nat.gcd (C.d i) (C.e k))) := by
  classical
  let p0 := WeakPair.ii i
  rw [xxy_relationCombination_formula]
  have hIII : (∑ x : Fin C.s × Fin C.t, P.v x.1 x.2 •
      (if (p0, k) = diagonalXxyLabel x then
        (binomZ (C.d x.1) 2 : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0)) =
      P.v i k •
        (binomZ (C.d i) 2 : ZMod (Nat.gcd (C.d p0.i) (C.e k))) := by
    have hq : (p0, k) = diagonalXxyLabel (i, k) := by rfl
    rw [hq]
    convert sum_smul_if_eq_of_injective diagonalXxyLabel
      diagonalXxyLabel_injective (i, k) (fun x => P.v x.1 x.2)
      (fun x => (binomZ (C.d x.1) 2 :
        ZMod (Nat.gcd (C.d p0.i) (C.e k)))) using 1
  have hV : (∑ q : WeakTriple C.s, P.w q •
      (if p0 = weakTriplePair q then
        (C.b q.i k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0)) =
      ∑ h : Fin C.s, if hhi : h ≤ i then
        P.w (WeakTriple.hii h i hhi) •
          (C.b h k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0 := by
    simp_rw [smul_ite, smul_zero]
    exact sum_weakTriplePair_ii i
      (fun q => P.w q •
        (C.b q.i k : ZMod (Nat.gcd (C.d p0.i) (C.e k))))
  have hVI : (∑ q : PrimeTriple C.s, P.w' q •
      (if p0 = primeTriplePair q then
        (C.b q.j k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    have hne : p0 ≠ primeTriplePair q := by
      intro h
      have hi := congrArg WeakPair.i h
      have hj := congrArg WeakPair.j h
      change i = q.i at hi
      change i = q.k at hj
      exact (ne_of_lt (q.2.1.trans_le q.2.2)) (hi.symm.trans hj)
    simp [hne]
  have hVII : (∑ q : DoublePrimeTriple C.s, P.w'' q •
      (if p0 = doublePrimeTriplePair q then
        (C.b q.k k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0)) =
      ∑ h : Fin C.s, if hih : i < h then
        P.w'' (DoublePrimeTriple.iih i h hih) •
          (C.b h k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0 := by
    simp_rw [smul_ite, smul_zero]
    exact sum_doublePrimeTriplePair_ii i
      (fun q => P.w'' q •
        (C.b q.k k : ZMod (Nat.gcd (C.d p0.i) (C.e k))))
  have hVcast := sum_dite_zmod_smul_cast
    (Nat.gcd (C.d p0.i) (C.e k)) (fun h : Fin C.s => h ≤ i)
    (fun h hhi => P.w (WeakTriple.hii h i hhi))
    (fun h _ => C.b h k)
  have hVIIcast := sum_dite_zmod_smul_cast
    (Nat.gcd (C.d p0.i) (C.e k)) (fun h : Fin C.s => i < h)
    (fun h hih => P.w'' (DoublePrimeTriple.iih i h hih))
    (fun h _ => C.b h k)
  dsimp [p0, diagonalXxyLabel] at hIII hV hVI hVII
  rw [hIII, hV, hVI, hVII, hVcast, hVIIcast]
  change _ = (_ : ZMod (Nat.gcd (C.d p0.i) (C.e k)))
  dsimp [p0]
  simp only [sub_zero, ]
  ring

set_option maxHeartbeats 800000 in
theorem xxy_relationCombination_distinct
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i j : Fin C.s) (hij : i < j) (k : Fin C.t) :
    xxyAt C D (WeakPair.mk i j hij.le) k
        (relationCombination C D lambda P) =
      -( ((∑ h : Fin C.s, if hhi : h ≤ i then
            P.w (WeakTriple.mk h i j hhi hij.le) * C.b h k else 0) +
          (∑ h : Fin C.s, if h₁ : i < h then if h₂ : h ≤ j then
            P.w' (PrimeTriple.mk i h j h₁ h₂) * C.b h k else 0 else 0) +
          (∑ h : Fin C.s, if hjh : j < h then
            P.w'' (DoublePrimeTriple.mk i j h hij.le hjh) * C.b h k else 0) : ℤ) :
        ZMod (Nat.gcd (C.d i) (C.e k))) := by
  classical
  let p0 := WeakPair.mk i j hij.le
  rw [xxy_relationCombination_formula]
  have hIII : (∑ x : Fin C.s × Fin C.t, P.v x.1 x.2 •
      (if (p0, k) = diagonalXxyLabel x then
        (binomZ (C.d x.1) 2 : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hne : (p0, k) ≠ diagonalXxyLabel x := by
      intro h
      have hi := congrArg (fun z => WeakPair.i z.1) h
      have hj := congrArg (fun z => WeakPair.j z.1) h
      change i = x.1 at hi
      change j = x.1 at hj
      exact (ne_of_lt hij) (hi.trans hj.symm)
    simp [hne]
  have hV : (∑ q : WeakTriple C.s, P.w q •
      (if p0 = weakTriplePair q then
        (C.b q.i k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0)) =
      ∑ h : Fin C.s, if hhi : h ≤ i then
        P.w (WeakTriple.mk h i j hhi hij.le) •
          (C.b h k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0 := by
    simp_rw [smul_ite, smul_zero]
    exact sum_weakTriplePair_ij i j hij
      (fun q => P.w q •
        (C.b q.i k : ZMod (Nat.gcd (C.d p0.i) (C.e k))))
  have hVI : (∑ q : PrimeTriple C.s, P.w' q •
      (if p0 = primeTriplePair q then
        (C.b q.j k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0)) =
      ∑ h : Fin C.s, if h₁ : i < h then if h₂ : h ≤ j then
        P.w' (PrimeTriple.mk i h j h₁ h₂) •
          (C.b h k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0 else 0 := by
    simp_rw [smul_ite, smul_zero]
    exact sum_primeTriplePair_ij i j hij
      (fun q => P.w' q •
        (C.b q.j k : ZMod (Nat.gcd (C.d p0.i) (C.e k))))
  have hVII : (∑ q : DoublePrimeTriple C.s, P.w'' q •
      (if p0 = doublePrimeTriplePair q then
        (C.b q.k k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0)) =
      ∑ h : Fin C.s, if hjh : j < h then
        P.w'' (DoublePrimeTriple.mk i j h hij.le hjh) •
          (C.b h k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0 := by
    simp_rw [smul_ite, smul_zero]
    exact sum_doublePrimeTriplePair_ij i j hij
      (fun q => P.w'' q •
        (C.b q.k k : ZMod (Nat.gcd (C.d p0.i) (C.e k))))
  have hVcast := sum_dite_zmod_smul_cast
    (Nat.gcd (C.d p0.i) (C.e k)) (fun h : Fin C.s => h ≤ i)
    (fun h hhi => P.w (WeakTriple.mk h i j hhi hij.le))
    (fun h _ => C.b h k)
  have hVIIcast := sum_dite_zmod_smul_cast
    (Nat.gcd (C.d p0.i) (C.e k)) (fun h : Fin C.s => j < h)
    (fun h hjh => P.w'' (DoublePrimeTriple.mk i j h hij.le hjh))
    (fun h _ => C.b h k)
  have hVIcast :
      (∑ h : Fin C.s, if h₁ : i < h then if h₂ : h ≤ j then
        P.w' (PrimeTriple.mk i h j h₁ h₂) •
          (C.b h k : ZMod (Nat.gcd (C.d p0.i) (C.e k))) else 0 else 0) =
      ((∑ h : Fin C.s, if h₁ : i < h then if h₂ : h ≤ j then
        P.w' (PrimeTriple.mk i h j h₁ h₂) * C.b h k else 0 else 0 : ℤ) :
          ZMod (Nat.gcd (C.d p0.i) (C.e k))) := by
    simp only [Int.cast_sum, apply_dite, Int.cast_zero]
    apply Finset.sum_congr rfl
    intro h _
    by_cases h₁ : i < h
    · by_cases h₂ : h ≤ j
      · simp only [dif_pos h₁, dif_pos h₂, Int.cast_mul]
        ring
      · simp [h₁, h₂]
    · simp [h₁]
  dsimp [p0, diagonalXxyLabel] at hIII hV hVI hVII
  rw [hIII, hV, hVI, hVII, hVcast, hVIcast, hVIIcast]
  change _ = (_ : ZMod (Nat.gcd (C.d p0.i) (C.e k)))
  dsimp [p0]
  simp only [zero_sub, Int.cast_add]
  ring

/-! ## XZ coordinates (T13) -/

theorem xzAt_xzUnit_of_ne (i a : Fin C.s) (l b : Fin C.r)
    (h : (i, l) ≠ (a, b)) :
    xzAt C D i l (CoordinateModule.xzUnit C D a b) = 0 := by
  by_cases hia : i = a
  · subst a
    have hlb : l ≠ b := fun e => h (by simp [e])
    change (Pi.single
      (M := fun x : Fin C.s =>
        (y : Fin C.r) → ZMod (Nat.gcd (C.d x) (C.f y))) i
      (Pi.single
        (M := fun y : Fin C.r => ZMod (Nat.gcd (C.d i) (C.f y))) b
        (1 : ZMod (Nat.gcd (C.d i) (C.f b))))) i l = 0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hlb]
  · change (Pi.single
      (M := fun x : Fin C.s =>
        (y : Fin C.r) → ZMod (Nat.gcd (C.d x) (C.f y))) a
      (Pi.single
        (M := fun y : Fin C.r => ZMod (Nat.gcd (C.d a) (C.f y))) b
        (1 : ZMod (Nat.gcd (C.d a) (C.f b))))) i l = 0
    rw [Pi.single_eq_of_ne hia]
    rfl

theorem xzAt_zsmul_xzUnit (i a : Fin C.s) (l b : Fin C.r) (n : ℤ) :
    xzAt C D i l (n • CoordinateModule.xzUnit C D a b) =
      if (i, l) = (a, b) then
        (n : ZMod (Nat.gcd (C.d i) (C.f l))) else 0 := by
  rw [map_zsmul]
  by_cases h : (i, l) = (a, b)
  · have hi := congrArg Prod.fst h
    have hl := congrArg Prod.snd h
    change i = a at hi
    change l = b at hl
    subst a
    subst b
    rw [xzAt_xzUnit_self]
    simp
  · rw [xzAt_xzUnit_of_ne C D i a l b h]
    simp [h]

theorem xzAt_Cxz (i : Fin C.s) (l : Fin C.r) (a b : Fin C.s) :
    xzAt C D i l (Cxz C D a b) =
      if i = b then (C.c a l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0 := by
  classical
  simp only [Cxz, map_sum, xzAt_zsmul_xzUnit]
  by_cases hib : i = b
  · subst b
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hm
      have hne : (i, l) ≠ (i, m) := by simp [Ne.symm hm]
      simp [hne]
    · simp
  · simp only [if_neg hib]
    apply Finset.sum_eq_zero
    intro m _
    have hne : (i, l) ≠ (b, m) := fun e => hib (congrArg Prod.fst e)
    simp [hne]

theorem xzAt_DeltaXZ (i : Fin C.s) (l : Fin C.r)
    (k : Fin C.t) (a : Fin C.s) :
    xzAt C D i l (DeltaXZ C D k a) =
      if i = a then
        (C.deltaCoeff k l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0 := by
  classical
  simp only [DeltaXZ, map_sum, xzAt_zsmul_xzUnit]
  by_cases hia : i = a
  · subst a
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hm
      have hne : (i, l) ≠ (i, m) := by simp [Ne.symm hm]
      simp [hne]
    · simp
  · simp only [if_neg hia]
    apply Finset.sum_eq_zero
    intro m _
    have hne : (i, l) ≠ (a, m) := fun e => hia (congrArg Prod.fst e)
    simp [hne]

theorem xzAt_alphaXZ (i : Fin C.s) (l : Fin C.r) (a b c : Fin C.s) :
    xzAt C D i l (alphaXZ C D a b c) =
      if i = c then
        (C.alpha a b l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0 := by
  classical
  simp only [alphaXZ, map_sum, xzAt_zsmul_xzUnit]
  by_cases hic : i = c
  · subst c
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hm
      have hne : (i, l) ≠ (i, m) := by simp [Ne.symm hm]
      simp [hne]
    · simp
  · simp only [if_neg hic]
    apply Finset.sum_eq_zero
    intro m _
    have hne : (i, l) ≠ (c, m) := fun e => hic (congrArg Prod.fst e)
    simp [hne]

@[simp] theorem xzAt_Bmixed (i : Fin C.s) (l : Fin C.r) (a b : Fin C.s) :
    xzAt C D i l (Bmixed C D a b) = 0 := by
  simp only [Bmixed, map_sum, map_zsmul]
  simp

@[simp] theorem xzAt_Bxxy (i : Fin C.s) (l : Fin C.r)
    (a : Fin C.s) (p : WeakPair C.s) : xzAt C D i l (Bxxy C D a p) = 0 := by
  simp only [Bxxy, map_sum, map_zsmul]
  simp

@[simp] theorem xzAt_alphaFreeZ (i : Fin C.s) (l : Fin C.r)
    (a b : Fin C.s) : xzAt C D i l (alphaFreeZ C D a b) = 0 := by
  simp only [alphaFreeZ, map_sum, map_zsmul]
  simp

@[simp] theorem xzAt_Byy (i : Fin C.s) (l : Fin C.r)
    (a : Fin C.s) (k : Fin C.t) : xzAt C D i l (Byy C D a k) = 0 := by
  simp only [Byy, map_sum, map_zsmul]
  simp

@[simp] theorem xzAt_centralK (i : Fin C.s) (l : Fin C.r)
    (a : Fin C.s) (k : Fin C.t) : xzAt C D i l (centralK C D a k) = 0 := by
  simp only [centralK, map_sum]
  apply Finset.sum_eq_zero
  intro b _
  split
  · rw [map_zsmul]
    simp
  · simp

@[simp] theorem xzAt_relationI (i : Fin C.s) (l b : Fin C.r) :
    xzAt C D i l (relationI C D b) = 0 := by
  simp only [relationI, map_sub, map_zsmul]
  simp

theorem xzAt_relationII (i : Fin C.s) (l : Fin C.r)
    (p : StrictPair C.s) :
    xzAt C D i l (relationII C D p) =
      -(C.dRatio p.i p.j : ℤ) •
        (if i = p.j then
          (C.alpha p.i p.j l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0) +
      (if i = p.i then
        (C.c p.j l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0) -
      (C.dRatio p.i p.j : ℤ) •
        (if i = p.j then
          (C.c p.i l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0) := by
  classical
  simp only [relationII, map_sub, map_add, map_zsmul,
    xzAt_alphaXZ, xzAt_Cxz]
  simp only [xzAt_cubicUnit, xzAt_Bmixed, xzAt_alphaFreeZ,
    xzAt_quarticUnit, xzAt_centralElement, smul_zero, sub_zero,
    zero_sub, add_zero]
  module

@[simp] theorem xzAt_relationIII (i : Fin C.s) (l : Fin C.r)
    (a : Fin C.s) (k : Fin C.t) : xzAt C D i l (relationIII C D a k) = 0 := by
  simp only [relationIII, map_sub, map_add, map_zsmul]
  simp

theorem xzAt_relationIV (i : Fin C.s) (l : Fin C.r)
    (a : Fin C.s) (k : Fin C.t) :
    xzAt C D i l (relationIV C D a k) =
      -(if i = a then
        (C.deltaCoeff k l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0) := by
  classical
  simp only [relationIV, map_sub, map_zsmul, xzAt_DeltaXZ]
  simp

theorem xzAt_relationV (i : Fin C.s) (l : Fin C.r)
    (q : WeakTriple C.s) :
    xzAt C D i l (relationV C D q) =
      -(if i = q.j then
        (C.alpha q.i q.k l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0) -
      (if i = q.k then
        (C.alpha q.i q.j l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0) := by
  classical
  simp only [relationV, map_sub, map_add, map_zsmul, xzAt_alphaXZ]
  simp only [xzAt_cubicUnit, xzAt_quarticUnit, xzAt_Bxxy,
    xzAt_centralElement, smul_zero, sub_zero, zero_add]
  simp only [zero_sub]

theorem xzAt_relationVI (i : Fin C.s) (l : Fin C.r)
    (q : PrimeTriple C.s) :
    xzAt C D i l (relationVI C D q) =
      -(if i = q.i then
        (C.alpha q.j q.k l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0) := by
  classical
  simp only [relationVI, map_sub, map_add, map_zsmul, xzAt_alphaXZ]
  simp only [xzAt_cubicUnit, xzAt_quarticUnit, xzAt_Bxxy,
    smul_zero, sub_zero, zero_add]
  simp

@[simp] theorem xzAt_relationVII (i : Fin C.s) (l : Fin C.r)
    (q : DoublePrimeTriple C.s) : xzAt C D i l (relationVII C D q) = 0 := by
  simp only [relationVII, map_sub, map_add, map_zsmul]
  simp

theorem xz_relationCombination_formula
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i : Fin C.s) (l : Fin C.r) :
    xzAt C D i l (relationCombination C D lambda P) =
      (∑ p : StrictPair C.s, P.u p •
        (-(C.dRatio p.i p.j : ℤ) •
            (if i = p.j then
              (C.alpha p.i p.j l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0) +
          (if i = p.i then
              (C.c p.j l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0) -
          (C.dRatio p.i p.j : ℤ) •
            (if i = p.j then
              (C.c p.i l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0))) -
      (∑ x : Fin C.s × Fin C.t, P.v' x.1 x.2 •
        (if i = x.1 then
          (C.deltaCoeff x.2 l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0)) -
      (∑ q : WeakTriple C.s, P.w q •
        (if i = q.j then
          (C.alpha q.i q.k l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0)) -
      (∑ q : WeakTriple C.s, P.w q •
        (if i = q.k then
          (C.alpha q.i q.j l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0)) -
      (∑ q : PrimeTriple C.s, P.w' q •
        (if i = q.i then
          (C.alpha q.j q.k l : ZMod (Nat.gcd (C.d i) (C.f l))) else 0)) := by
  classical
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, xzAt_relationI,
    xzAt_relationII, xzAt_relationIII, xzAt_relationIV,
    xzAt_relationV, xzAt_relationVI, xzAt_relationVII,
    smul_zero, Finset.sum_const_zero, zero_add, smul_sub, smul_add,
    smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

theorem sum_prod_first {α β M : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [AddCommMonoid M] (a : α) (F : α × β → M) :
    (∑ x : α × β, if a = x.1 then F x else 0) = ∑ b : β, F (a, b) := by
  classical
  rw [sum_ite_eq_sum_subtype]
  let e : {x : α × β // a = x.1} ≃ β := {
    toFun := fun x => x.1.2
    invFun := fun b => ⟨(a, b), rfl⟩
    left_inv := fun x => by
      apply Subtype.ext
      exact Prod.ext x.2 rfl
    right_inv := fun b => by rfl }
  apply Fintype.sum_equiv e
  intro x
  congr 1
  exact Prod.ext x.2.symm rfl

theorem sum_weakTriple_middle {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (F : WeakTriple n → M) :
    (∑ q : WeakTriple n, if i = q.j then F q else 0) =
      ∑ g : Fin n, ∑ h : Fin n,
        if hgi : g ≤ i then if hih : i ≤ h then
          F (WeakTriple.mk g i h hgi hih) else 0 else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype]
  let e : {q : WeakTriple n // i = q.j} ≃
      {g : Fin n // g ≤ i} × {h : Fin n // i ≤ h} := {
    toFun := fun q => ⟨⟨q.1.i, q.1.2.1.trans_eq q.2.symm⟩,
      ⟨q.1.k, q.2.trans_le q.1.2.2⟩⟩
    invFun := fun gh => ⟨WeakTriple.mk gh.1 i gh.2 gh.1.2 gh.2.2, rfl⟩
    left_inv := fun q => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact q.2
        · rfl
    right_inv := fun gh => by rfl }
  have hrhs :
      (∑ g : Fin n, ∑ h : Fin n,
        if hgi : g ≤ i then if hih : i ≤ h then
          F (WeakTriple.mk g i h hgi hih) else 0 else 0) =
      ∑ g : {g : Fin n // g ≤ i}, ∑ h : {h : Fin n // i ≤ h},
        F (WeakTriple.mk g i h g.2 h.2) := by
    rw [← Fintype.sum_prod_type (fun gh : Fin n × Fin n =>
      if hgi : gh.1 ≤ i then if hih : i ≤ gh.2 then
        F (WeakTriple.mk gh.1 i gh.2 hgi hih) else 0 else 0)]
    rw [sum_dite_eq_sum_subtype]
    rw [sum_dite_eq_sum_subtype]
    let e' : {gh : {x : Fin n × Fin n // x.1 ≤ i} // i ≤ gh.1.2} ≃
        {g : Fin n // g ≤ i} × {h : Fin n // i ≤ h} := {
      toFun := fun gh => ⟨⟨gh.1.1.1, gh.1.2⟩, ⟨gh.1.1.2, gh.2⟩⟩
      invFun := fun gh =>
        ⟨⟨((gh.1 : Fin n), (gh.2 : Fin n)), gh.1.2⟩, gh.2.2⟩
      left_inv := fun gh => by rfl
      right_inv := fun gh => by rfl }
    rw [← Fintype.sum_prod_type (fun gh :
      {g : Fin n // g ≤ i} × {h : Fin n // i ≤ h} =>
        F (WeakTriple.mk gh.1 i gh.2 gh.1.2 gh.2.2))]
    apply Fintype.sum_equiv e'
    intro gh
    rfl
  rw [hrhs]
  rw [← Fintype.sum_prod_type (fun gh :
    {g : Fin n // g ≤ i} × {h : Fin n // i ≤ h} =>
      F (WeakTriple.mk gh.1 i gh.2 gh.1.2 gh.2.2))]
  apply Fintype.sum_equiv e
  intro gh
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact gh.2.symm
    · rfl

theorem sum_weakTriple_last {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (F : WeakTriple n → M) :
    (∑ q : WeakTriple n, if i = q.k then F q else 0) =
      ∑ g : Fin n, ∑ h : Fin n,
        if hgh : g ≤ h then if hhi : h ≤ i then
          F (WeakTriple.mk g h i hgh hhi) else 0 else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype]
  let e : {q : WeakTriple n // i = q.k} ≃
      {gh : Fin n × Fin n // gh.1 ≤ gh.2 ∧ gh.2 ≤ i} := {
    toFun := fun q => ⟨(q.1.i, q.1.j),
      ⟨q.1.2.1, q.1.2.2.trans_eq q.2.symm⟩⟩
    invFun := fun gh =>
      ⟨WeakTriple.mk gh.1.1 gh.1.2 i gh.2.1 gh.2.2, rfl⟩
    left_inv := fun q => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact q.2
    right_inv := fun gh => by rfl }
  have hrhs :
      (∑ g : Fin n, ∑ h : Fin n,
        if hgh : g ≤ h then if hhi : h ≤ i then
          F (WeakTriple.mk g h i hgh hhi) else 0 else 0) =
      ∑ gh : {gh : Fin n × Fin n // gh.1 ≤ gh.2 ∧ gh.2 ≤ i},
        F (WeakTriple.mk gh.1.1 gh.1.2 i gh.2.1 gh.2.2) := by
    rw [← Fintype.sum_prod_type (fun gh : Fin n × Fin n =>
      if hgh : gh.1 ≤ gh.2 then if hhi : gh.2 ≤ i then
        F (WeakTriple.mk gh.1 gh.2 i hgh hhi) else 0 else 0)]
    rw [sum_dite_eq_sum_subtype]
    rw [sum_dite_eq_sum_subtype]
    let e' : {gh : {x : Fin n × Fin n // x.1 ≤ x.2} // gh.1.2 ≤ i} ≃
        {gh : Fin n × Fin n // gh.1 ≤ gh.2 ∧ gh.2 ≤ i} := {
      toFun := fun gh => ⟨gh.1, gh.1.2, gh.2⟩
      invFun := fun gh => ⟨⟨gh.1, gh.2.1⟩, gh.2.2⟩
      left_inv := fun gh => by rfl
      right_inv := fun gh => by rfl }
    apply Fintype.sum_equiv e'
    intro gh
    rfl
  rw [hrhs]
  apply Fintype.sum_equiv e
  intro q
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact q.2.symm

theorem sum_primeTriple_first {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (F : PrimeTriple n → M) :
    (∑ q : PrimeTriple n, if i = q.i then F q else 0) =
      ∑ g : Fin n, ∑ h : Fin n,
        if hig : i < g then if hgh : g ≤ h then
          F (PrimeTriple.mk i g h hig hgh) else 0 else 0 := by
  classical
  rw [sum_ite_eq_sum_subtype]
  let e : {q : PrimeTriple n // i = q.i} ≃
      {gh : Fin n × Fin n // i < gh.1 ∧ gh.1 ≤ gh.2} := {
    toFun := fun q => ⟨(q.1.j, q.1.k),
      ⟨q.2.trans_lt q.1.2.1, q.1.2.2⟩⟩
    invFun := fun gh =>
      ⟨PrimeTriple.mk i gh.1.1 gh.1.2 gh.2.1 gh.2.2, rfl⟩
    left_inv := fun q => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact q.2
      · rfl
    right_inv := fun gh => by rfl }
  have hrhs :
      (∑ g : Fin n, ∑ h : Fin n,
        if hig : i < g then if hgh : g ≤ h then
          F (PrimeTriple.mk i g h hig hgh) else 0 else 0) =
      ∑ gh : {gh : Fin n × Fin n // i < gh.1 ∧ gh.1 ≤ gh.2},
        F (PrimeTriple.mk i gh.1.1 gh.1.2 gh.2.1 gh.2.2) := by
    rw [← Fintype.sum_prod_type (fun gh : Fin n × Fin n =>
      if hig : i < gh.1 then if hgh : gh.1 ≤ gh.2 then
        F (PrimeTriple.mk i gh.1 gh.2 hig hgh) else 0 else 0)]
    rw [sum_dite_eq_sum_subtype]
    rw [sum_dite_eq_sum_subtype]
    let e' : {gh : {x : Fin n × Fin n // i < x.1} // gh.1.1 ≤ gh.1.2} ≃
        {gh : Fin n × Fin n // i < gh.1 ∧ gh.1 ≤ gh.2} := {
      toFun := fun gh => ⟨gh.1, gh.1.2, gh.2⟩
      invFun := fun gh => ⟨⟨gh.1, gh.2.1⟩, gh.2.2⟩
      left_inv := fun gh => by rfl
      right_inv := fun gh => by rfl }
    apply Fintype.sum_equiv e'
    intro gh
    rfl
  rw [hrhs]
  apply Fintype.sum_equiv e
  intro q
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · exact q.2.symm
  · rfl

theorem sum_zmod_smul_cast {α : Type*} [Fintype α]
    (m : ℕ) (c b : α → ℤ) :
    (∑ x, c x • (b x : ZMod m)) =
      ((∑ x, c x * b x : ℤ) : ZMod m) := by
  classical
  simp only [Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem sum_dite_dite_zmod_smul_cast {α β : Type*}
    [Fintype α] [Fintype β] (m : ℕ)
    (p : α → Prop) [DecidablePred p]
    (q : α → β → Prop) [∀ a, DecidablePred (q a)]
    (c b : (a : α) → (z : β) → p a → q a z → ℤ) :
    (∑ a, ∑ z, if hp : p a then if hq : q a z then
        c a z hp hq • (b a z hp hq : ZMod m) else 0 else 0) =
      ((∑ a, ∑ z, if hp : p a then if hq : q a z then
        c a z hp hq * b a z hp hq else 0 else 0 : ℤ) : ZMod m) := by
  classical
  simp only [Int.cast_sum, apply_dite, Int.cast_zero]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : p a
  · by_cases hq : q a z
    · simp only [dif_pos hp, dif_pos hq, Int.cast_mul]
      ring
    · simp [hp, hq]
  · simp [hp]

theorem sum_dite_dite₂_zmod_smul_cast {α β : Type*}
    [Fintype α] [Fintype β] (m : ℕ)
    (p q : α → β → Prop) [∀ a, DecidablePred (p a)]
    [∀ a, DecidablePred (q a)]
    (c b : (a : α) → (z : β) → p a z → q a z → ℤ) :
    (∑ a, ∑ z, if hp : p a z then if hq : q a z then
        c a z hp hq • (b a z hp hq : ZMod m) else 0 else 0) =
      ((∑ a, ∑ z, if hp : p a z then if hq : q a z then
        c a z hp hq * b a z hp hq else 0 else 0 : ℤ) : ZMod m) := by
  classical
  simp only [Int.cast_sum, apply_dite, Int.cast_zero]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : p a z
  · by_cases hq : q a z
    · simp only [dif_pos hp, dif_pos hq, Int.cast_mul]
      ring
    · simp [hp, hq]
  · simp [hp]

set_option maxHeartbeats 1200000 in
theorem xz_relationCombination
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (i : Fin C.s) (l : Fin C.r) :
    xzAt C D i l (relationCombination C D lambda P) =
      (-(∑ h : Fin C.s, if hhi : h < i then
          P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) *
            C.alpha h i l else 0) +
        (∑ h : Fin C.s, if hih : i < h then
          P.u (StrictPair.mk i h hih) * C.c h l else 0) -
        (∑ h : Fin C.s, if hhi : h < i then
          P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) *
            C.c h l else 0) -
        (∑ k : Fin C.t, P.v' i k * C.deltaCoeff k l) -
        (∑ g : Fin C.s, ∑ h : Fin C.s,
          if hgi : g ≤ i then if hih : i ≤ h then
            P.w (WeakTriple.mk g i h hgi hih) * C.alpha g h l else 0 else 0) -
        (∑ g : Fin C.s, ∑ h : Fin C.s,
          if hgh : g ≤ h then if hhi : h ≤ i then
            P.w (WeakTriple.mk g h i hgh hhi) * C.alpha g h l else 0 else 0) -
        (∑ g : Fin C.s, ∑ h : Fin C.s,
          if hig : i < g then if hgh : g ≤ h then
            P.w' (PrimeTriple.mk i g h hig hgh) * C.alpha g h l else 0 else 0) :
          ZMod (Nat.gcd (C.d i) (C.f l))) := by
  classical
  rw [xz_relationCombination_formula]
  let m := Nat.gcd (C.d i) (C.f l)
  have hIIA : (∑ p : StrictPair C.s,
      (P.u p * (C.dRatio p.i p.j : ℤ)) •
        (if i = p.j then (C.alpha p.i p.j l : ZMod m) else 0)) =
      ((∑ h : Fin C.s, if hhi : h < i then
        P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) *
          C.alpha h i l else 0 : ℤ) : ZMod m) := by
    simp_rw [smul_ite, smul_zero]
    rw [sum_strictPair_second]
    simp only [StrictPair.i, StrictPair.j, StrictPair.mk]
    simpa only [StrictPair.i, StrictPair.j, StrictPair.mk] using
      (sum_dite_zmod_smul_cast m (fun h : Fin C.s => h < i)
        (fun h hhi => P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ))
        (fun h _ => C.alpha h i l))
  have hIIC₁ : (∑ p : StrictPair C.s, P.u p •
      (if i = p.i then (C.c p.j l : ZMod m) else 0)) =
      ((∑ h : Fin C.s, if hih : i < h then
        P.u (StrictPair.mk i h hih) * C.c h l else 0 : ℤ) : ZMod m) := by
    simp_rw [smul_ite, smul_zero]
    rw [sum_strictPair_first]
    simp only [StrictPair.j, StrictPair.mk]
    simpa only [StrictPair.i, StrictPair.j, StrictPair.mk] using
      (sum_dite_zmod_smul_cast m (fun h : Fin C.s => i < h)
        (fun h hih => P.u (StrictPair.mk i h hih))
        (fun h _ => C.c h l))
  have hIIC₂ : (∑ p : StrictPair C.s,
      (P.u p * (C.dRatio p.i p.j : ℤ)) •
        (if i = p.j then (C.c p.i l : ZMod m) else 0)) =
      ((∑ h : Fin C.s, if hhi : h < i then
        P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) *
          C.c h l else 0 : ℤ) : ZMod m) := by
    simp_rw [smul_ite, smul_zero]
    rw [sum_strictPair_second]
    simp only [StrictPair.i, StrictPair.j, StrictPair.mk]
    simpa only [StrictPair.i, StrictPair.j, StrictPair.mk] using
      (sum_dite_zmod_smul_cast m (fun h : Fin C.s => h < i)
        (fun h hhi => P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ))
        (fun h _ => C.c h l))
  have hII : (∑ p : StrictPair C.s, P.u p •
      (-(C.dRatio p.i p.j : ℤ) •
          (if i = p.j then (C.alpha p.i p.j l : ZMod m) else 0) +
        (if i = p.i then (C.c p.j l : ZMod m) else 0) -
        (C.dRatio p.i p.j : ℤ) •
          (if i = p.j then (C.c p.i l : ZMod m) else 0))) =
      -((∑ h : Fin C.s, if hhi : h < i then
        P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) *
          C.alpha h i l else 0 : ℤ) : ZMod m) +
      ((∑ h : Fin C.s, if hih : i < h then
        P.u (StrictPair.mk i h hih) * C.c h l else 0 : ℤ) : ZMod m) -
      ((∑ h : Fin C.s, if hhi : h < i then
        P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) *
          C.c h l else 0 : ℤ) : ZMod m) := by
    simp only [smul_add, smul_sub, smul_neg, smul_smul, neg_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, hIIA, hIIC₁, hIIC₂]
  have hIV : (∑ x : Fin C.s × Fin C.t, P.v' x.1 x.2 •
      (if i = x.1 then (C.deltaCoeff x.2 l : ZMod m) else 0)) =
      ((∑ k : Fin C.t, P.v' i k * C.deltaCoeff k l : ℤ) : ZMod m) := by
    simp_rw [smul_ite, smul_zero]
    rw [sum_prod_first]
    exact sum_zmod_smul_cast m (fun k => P.v' i k)
      (fun k => C.deltaCoeff k l)
  have hVM : (∑ q : WeakTriple C.s, P.w q •
      (if i = q.j then (C.alpha q.i q.k l : ZMod m) else 0)) =
      ((∑ g : Fin C.s, ∑ h : Fin C.s,
        if hgi : g ≤ i then if hih : i ≤ h then
          P.w (WeakTriple.mk g i h hgi hih) * C.alpha g h l else 0 else 0 : ℤ) :
        ZMod m) := by
    simp_rw [smul_ite, smul_zero]
    rw [sum_weakTriple_middle]
    exact sum_dite_dite_zmod_smul_cast m
      (fun g : Fin C.s => g ≤ i) (fun _ h : Fin C.s => i ≤ h)
      (fun g h hgi hih => P.w (WeakTriple.mk g i h hgi hih))
      (fun g h _ _ => C.alpha g h l)
  have hVL : (∑ q : WeakTriple C.s, P.w q •
      (if i = q.k then (C.alpha q.i q.j l : ZMod m) else 0)) =
      ((∑ g : Fin C.s, ∑ h : Fin C.s,
        if hgh : g ≤ h then if hhi : h ≤ i then
          P.w (WeakTriple.mk g h i hgh hhi) * C.alpha g h l else 0 else 0 : ℤ) :
        ZMod m) := by
    simp_rw [smul_ite, smul_zero]
    rw [sum_weakTriple_last]
    exact sum_dite_dite₂_zmod_smul_cast m
      (fun g h : Fin C.s => g ≤ h) (fun _ h : Fin C.s => h ≤ i)
      (fun g h hgh hhi => P.w (WeakTriple.mk g h i hgh hhi))
      (fun g h _ _ => C.alpha g h l)
  have hVIF : (∑ q : PrimeTriple C.s, P.w' q •
      (if i = q.i then (C.alpha q.j q.k l : ZMod m) else 0)) =
      ((∑ g : Fin C.s, ∑ h : Fin C.s,
        if hig : i < g then if hgh : g ≤ h then
          P.w' (PrimeTriple.mk i g h hig hgh) * C.alpha g h l else 0 else 0 : ℤ) :
        ZMod m) := by
    simp_rw [smul_ite, smul_zero]
    rw [sum_primeTriple_first]
    exact sum_dite_dite₂_zmod_smul_cast m
      (fun g _ : Fin C.s => i < g) (fun g h : Fin C.s => g ≤ h)
      (fun g h hig hgh => P.w' (PrimeTriple.mk i g h hig hgh))
      (fun g h _ _ => C.alpha g h l)
  change _ = (_ : ZMod m)
  rw [hII, hIV, hVM, hVL, hVIF]

/-! ## YY coordinates (T14--T15) -/

theorem yyAt_yyUnit_of_ne (p a : WeakPair C.t) (h : p ≠ a) :
    yyAt C D p (CoordinateModule.yyUnit C D a) = 0 := by
  change (Pi.single (M := fun b : WeakPair C.t => ZMod (C.e b.i)) a
    (1 : ZMod (C.e a.i))) p = 0
  rw [Pi.single_eq_of_ne h]

theorem yyAt_zsmul_yyUnit (p a : WeakPair C.t) (n : ℤ) :
    yyAt C D p (n • CoordinateModule.yyUnit C D a) =
      if p = a then (n : ZMod (C.e p.i)) else 0 := by
  rw [map_zsmul]
  by_cases h : p = a
  · subst a
    rw [yyAt_yyUnit_self]
    simp
  · rw [yyAt_yyUnit_of_ne C D p a h]
    simp [h]

theorem sortedWeakPair_eq_ii_iff {n : ℕ} (a b k : Fin n) :
    sortedWeakPair a b = WeakPair.ii k ↔ a = k ∧ b = k := by
  classical
  constructor
  · intro h
    by_cases hab : a ≤ b
    · rw [sortedWeakPair_of_le a b hab] at h
      exact ⟨congrArg WeakPair.i h, congrArg WeakPair.j h⟩
    · have hba : b < a := lt_of_not_ge hab
      rw [sortedWeakPair_of_lt a b hba] at h
      exact ⟨congrArg WeakPair.j h, congrArg WeakPair.i h⟩
  · rintro ⟨ha, hb⟩
    subst a
    subst b
    rw [sortedWeakPair_of_le k k le_rfl]
    apply Subtype.ext
    rfl

theorem sortedWeakPair_eq_strict_iff {n : ℕ} (a b k l : Fin n)
    (hkl : k < l) :
    sortedWeakPair a b = WeakPair.mk k l hkl.le ↔
      (a = k ∧ b = l) ∨ (a = l ∧ b = k) := by
  classical
  constructor
  · intro h
    by_cases hab : a ≤ b
    · rw [sortedWeakPair_of_le a b hab] at h
      exact Or.inl ⟨congrArg WeakPair.i h, congrArg WeakPair.j h⟩
    · have hba : b < a := lt_of_not_ge hab
      rw [sortedWeakPair_of_lt a b hba] at h
      exact Or.inr ⟨congrArg WeakPair.j h, congrArg WeakPair.i h⟩
  · intro hab
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst a
      subst b
      rw [sortedWeakPair_of_le k l hkl.le]
    · subst a
      subst b
      rw [sortedWeakPair_of_lt l k hkl]

theorem yyAt_Byy_diag (k : Fin C.t) (a : Fin C.s) (b : Fin C.t) :
    yyAt C D (WeakPair.ii k) (Byy C D a b) =
      if b = k then (C.b a k : ZMod (C.e k)) else 0 := by
  classical
  simp only [Byy, map_sum, yyAt_zsmul_yyUnit]
  by_cases hbk : b = k
  · subst b
    rw [Finset.sum_eq_single k]
    · have hself : WeakPair.ii k = sortedWeakPair k k := by
        symm
        exact (sortedWeakPair_eq_ii_iff k k k).mpr ⟨rfl, rfl⟩
      rw [if_pos hself]
      rw [if_pos rfl]
    · intro l _ hl
      have hne : WeakPair.ii k ≠ sortedWeakPair k l := by
        intro h
        have hs := (sortedWeakPair_eq_ii_iff k l k).mp h.symm
        exact hl hs.2
      simp [hne]
    · simp
  · simp only [if_neg hbk]
    apply Finset.sum_eq_zero
    intro l _
    have hne : WeakPair.ii k ≠ sortedWeakPair b l := by
      intro h
      have hs := (sortedWeakPair_eq_ii_iff b l k).mp h.symm
      exact hbk hs.1
    simp [hne]

theorem yyAt_Byy_strict (k l : Fin C.t) (hkl : k < l)
    (a : Fin C.s) (b : Fin C.t) :
    yyAt C D (WeakPair.mk k l hkl.le) (Byy C D a b) =
      (if b = k then (C.b a l : ZMod (C.e k)) else 0) +
      (if b = l then (C.b a k : ZMod (C.e k)) else 0) := by
  classical
  simp only [Byy, map_sum, yyAt_zsmul_yyUnit]
  by_cases hbk : b = k
  · subst b
    have hklne : k ≠ l := ne_of_lt hkl
    rw [Finset.sum_eq_single l]
    · have hself : WeakPair.mk k l hkl.le = sortedWeakPair k l := by
        symm
        exact (sortedWeakPair_eq_strict_iff k l k l hkl).mpr
          (Or.inl ⟨rfl, rfl⟩)
      rw [if_pos hself]
      simp [hklne]
    · intro m _ hm
      have hne : WeakPair.mk k l hkl.le ≠ sortedWeakPair k m := by
        intro h
        rcases (sortedWeakPair_eq_strict_iff k m k l hkl).mp h.symm with
          hcase | hcase
        · exact hm hcase.2
        · exact hklne hcase.1
      simp [hne]
    · simp
  · by_cases hbl : b = l
    · subst b
      rw [Finset.sum_eq_single k]
      · have hself : WeakPair.mk k l hkl.le = sortedWeakPair l k := by
          symm
          exact (sortedWeakPair_eq_strict_iff l k k l hkl).mpr
            (Or.inr ⟨rfl, rfl⟩)
        rw [if_pos hself]
        simp [hbk]
      · intro m _ hm
        have hne : WeakPair.mk k l hkl.le ≠ sortedWeakPair l m := by
          intro h
          rcases (sortedWeakPair_eq_strict_iff l m k l hkl).mp h.symm with
            hcase | hcase
          · exact hbk hcase.1
          · exact hm hcase.2
        simp [hne]
      · simp
    · simp only [if_neg hbk, if_neg hbl, zero_add]
      apply Finset.sum_eq_zero
      intro m _
      have hne : WeakPair.mk k l hkl.le ≠ sortedWeakPair b m := by
        intro h
        rcases (sortedWeakPair_eq_strict_iff b m k l hkl).mp h.symm with
          hcase | hcase
        · exact hbk hcase.1
        · exact hbl hcase.1
      simp [hne]

theorem sum_prod_second {α β M : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [AddCommMonoid M] (b : β) (F : α × β → M) :
    (∑ x : α × β, if x.2 = b then F x else 0) = ∑ a : α, F (a, b) := by
  classical
  rw [sum_ite_eq_sum_subtype]
  let e : {x : α × β // x.2 = b} ≃ α := {
    toFun := fun x => x.1.1
    invFun := fun a => ⟨(a, b), rfl⟩
    left_inv := fun x => by
      apply Subtype.ext
      exact Prod.ext rfl x.2.symm
    right_inv := fun a => by rfl }
  apply Fintype.sum_equiv e
  intro x
  congr 1
  exact Prod.ext rfl x.2

@[simp] theorem yyAt_Bmixed (p : WeakPair C.t) (a b : Fin C.s) :
    yyAt C D p (Bmixed C D a b) = 0 := by
  simp only [Bmixed, map_sum, map_zsmul]
  simp

@[simp] theorem yyAt_Bxxy (p : WeakPair C.t) (a : Fin C.s)
    (b : WeakPair C.s) : yyAt C D p (Bxxy C D a b) = 0 := by
  simp only [Bxxy, map_sum, map_zsmul]
  simp

@[simp] theorem yyAt_Cxz (p : WeakPair C.t) (a b : Fin C.s) :
    yyAt C D p (Cxz C D a b) = 0 := by
  simp only [Cxz, map_sum, map_zsmul]
  simp

@[simp] theorem yyAt_DeltaXZ (p : WeakPair C.t) (k : Fin C.t)
    (a : Fin C.s) : yyAt C D p (DeltaXZ C D k a) = 0 := by
  simp only [DeltaXZ, map_sum, map_zsmul]
  simp

@[simp] theorem yyAt_alphaFreeZ (p : WeakPair C.t) (a b : Fin C.s) :
    yyAt C D p (alphaFreeZ C D a b) = 0 := by
  simp only [alphaFreeZ, map_sum, map_zsmul]
  simp

@[simp] theorem yyAt_alphaXZ (p : WeakPair C.t) (a b c : Fin C.s) :
    yyAt C D p (alphaXZ C D a b c) = 0 := by
  simp only [alphaXZ, map_sum, map_zsmul]
  simp

@[simp] theorem yyAt_centralK (p : WeakPair C.t) (a : Fin C.s)
    (k : Fin C.t) : yyAt C D p (centralK C D a k) = 0 := by
  simp only [centralK, map_sum]
  apply Finset.sum_eq_zero
  intro l _
  split
  · rw [map_zsmul]
    simp
  · simp

set_option maxHeartbeats 800000 in
theorem yy_relationCombination_diag
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t) (k : Fin C.t) :
    yyAt C D (WeakPair.ii k) (relationCombination C D lambda P) =
      -((∑ i : Fin C.s, P.v i k * C.b i k : ℤ) : ZMod (C.e k)) := by
  classical
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, relationI, relationII,
    relationIII, relationIV, relationV, relationVI, relationVII,
    map_sub]
  simp only [yyAt_cubicUnit, yyAt_mixedUnit, yyAt_freeZUnit,
    yyAt_quarticUnit, yyAt_xxyUnit, yyAt_centralElement,
    smul_zero, zero_sub, sub_zero, zero_add, add_zero]
  simp only [yyAt_Byy_diag, yyAt_centralK, yyAt_Bmixed,
    yyAt_alphaFreeZ, yyAt_alphaXZ, yyAt_Cxz, yyAt_DeltaXZ, yyAt_Bxxy]
  simp only [smul_neg, smul_ite, smul_zero,
    sub_zero, zero_add, add_zero, neg_zero,
    Finset.sum_neg_distrib, 
    Finset.sum_const_zero]
  have hfiber : (∑ x : Fin C.s × Fin C.t,
      if x.2 = k then P.v x.1 x.2 • (C.b x.1 k : ZMod (C.e k)) else 0) =
      ∑ i : Fin C.s, P.v i k • (C.b i k : ZMod (C.e k)) :=
    sum_prod_second k (fun x => P.v x.1 x.2 • (C.b x.1 k : ZMod (C.e k)))
  rw [hfiber, sum_zmod_smul_cast]

set_option maxHeartbeats 800000 in
theorem yy_relationCombination_strict
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (k l : Fin C.t) (hkl : k < l) :
    yyAt C D (WeakPair.mk k l hkl.le)
        (relationCombination C D lambda P) =
      -(((∑ i : Fin C.s, P.v i k * C.b i l) +
          (∑ i : Fin C.s, P.v i l * C.b i k) : ℤ) : ZMod (C.e k)) := by
  classical
  rw [relationCombination_eq_family_sums]
  simp only [map_add, map_sum, map_zsmul, relationI, relationII,
    relationIII, relationIV, relationV, relationVI, relationVII,
    map_sub]
  simp only [yyAt_cubicUnit, yyAt_mixedUnit, yyAt_freeZUnit,
    yyAt_quarticUnit, yyAt_xxyUnit, yyAt_centralElement,
    smul_zero, zero_sub, sub_zero, zero_add, add_zero]
  simp only [yyAt_Byy_strict C D k l hkl, yyAt_centralK, yyAt_Bmixed,
    yyAt_alphaFreeZ, yyAt_alphaXZ, yyAt_Cxz, yyAt_DeltaXZ, yyAt_Bxxy]
  simp only [smul_neg, smul_add, smul_ite, smul_zero,
    sub_zero, zero_add, add_zero, neg_zero,
    Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.sum_const_zero]
  have hk : (∑ x : Fin C.s × Fin C.t,
      if x.2 = k then P.v x.1 x.2 • (C.b x.1 l : ZMod (C.e k)) else 0) =
      ∑ i : Fin C.s, P.v i k • (C.b i l : ZMod (C.e k)) :=
    sum_prod_second k (fun x => P.v x.1 x.2 • (C.b x.1 l : ZMod (C.e k)))
  have hl : (∑ x : Fin C.s × Fin C.t,
      if x.2 = l then P.v x.1 x.2 • (C.b x.1 k : ZMod (C.e k)) else 0) =
      ∑ i : Fin C.s, P.v i l • (C.b i k : ZMod (C.e k)) :=
    sum_prod_second l (fun x => P.v x.1 x.2 • (C.b x.1 k : ZMod (C.e k)))
  rw [hk, hl, sum_zmod_smul_cast, sum_zmod_smul_cast]
  simp only [Int.cast_add]

/-! ## Assembly of the fourteen arithmetic conditions -/

/-- Vanishing of precisely the six coordinate blocks retained by `pi`. -/
def VisibleCoordinatesZero (e : CoordinateModule C D) : Prop :=
  (∀ q : WeakTriple C.s, cubicAt C D q e = 0) ∧
  (∀ i : Fin C.s, ∀ k : Fin C.t, mixedAt C D i k e = 0) ∧
  (∀ q : WeakQuadruple C.s, quarticAt C D q e = 0) ∧
  (∀ p : WeakPair C.s, ∀ k : Fin C.t, xxyAt C D p k e = 0) ∧
  (∀ i : Fin C.s, ∀ l : Fin C.r, xzAt C D i l e = 0) ∧
  (∀ p : WeakPair C.t, yyAt C D p e = 0)

theorem visibleCoordinatesZero_of_admissible
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (hP : AdmissibleExplicit C P) :
    VisibleCoordinatesZero C D (relationCombination C D lambda P) := by
  classical
  constructor
  · rintro ⟨⟨i, j, k⟩, hij, hjk⟩
    by_cases h₁ : i = j
    · subst j
      by_cases h₂ : i = k
      · subst k
        have hq : (⟨(i, i, i), hij, hjk⟩ : WeakTriple C.s) =
            WeakTriple.iii i := by rfl
        rw [hq, cubic_relationCombination_iii]
        simp [hP.t2]
      · have hik : i < k := lt_of_le_of_ne hjk h₂
        have hq : (⟨(i, i, k), le_rfl, hjk⟩ : WeakTriple C.s) =
            WeakTriple.iij i k hik := by rfl
        rw [hq, cubic_relationCombination_iij]
        exact hP.t3 i k hik
    · have hij' : i < j := lt_of_le_of_ne hij h₁
      by_cases h₂ : j = k
      · subst k
        have hq : (⟨(i, j, j), hij, le_rfl⟩ : WeakTriple C.s) =
            WeakTriple.ijj i j hij' := by rfl
        rw [hq, cubic_relationCombination_ijj]
        exact hP.t4 i j hij'
      · have hjk' : j < k := lt_of_le_of_ne hjk h₂
        let q : StrictTriple C.s := StrictTriple.mk i j k hij' hjk'
        have hq : (⟨(i, j, k), hij, hjk⟩ : WeakTriple C.s) =
            WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2.le := by rfl
        rw [hq, cubic_relationCombination_strict]
        exact hP.t5 q
  constructor
  · intro i k
    rw [mixed_relationCombination]
    exact hP.t6 i k
  constructor
  · rintro ⟨⟨i, j, k, l⟩, hij, hjk, hkl⟩
    by_cases h₁ : i = j
    · subst j
      by_cases h₂ : i = k
      · subst k
        by_cases h₃ : i = l
        · subst l
          have hq : (⟨(i, i, i, i), hij, hjk, hkl⟩ :
              WeakQuadruple C.s) =
              WeakQuadruple.mk i i i i le_rfl le_rfl le_rfl := by rfl
          rw [hq, quartic_relationCombination_iiii]
          simp [hP.t2]
        · have hil : i < l := lt_of_le_of_ne hkl h₃
          have hq : (⟨(i, i, i, l), le_rfl, le_rfl, hkl⟩ :
              WeakQuadruple C.s) = WeakQuadruple.iiij i l hil.le := by rfl
          rw [hq, quartic_relationCombination_iiij C D lambda P i l hil]
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t7 i l hil)
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hz
      · have hik : i < k := lt_of_le_of_ne hjk h₂
        by_cases h₃ : k = l
        · subst l
          have hq : (⟨(i, i, k, k), le_rfl, hjk, le_rfl⟩ :
              WeakQuadruple C.s) = WeakQuadruple.iijj i k hik.le := by rfl
          rw [hq, quartic_relationCombination_iijj C D lambda P i k hik]
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t8 i k hik)
          simpa only [Int.cast_add, Int.cast_mul] using hz
        · have hkl' : k < l := lt_of_le_of_ne hkl h₃
          let q : StrictTriple C.s := StrictTriple.mk i k l hik hkl'
          have hq : (⟨(i, i, k, l), le_rfl, hjk, hkl⟩ :
              WeakQuadruple C.s) =
              WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2.le := by rfl
          rw [hq, quartic_relationCombination_iijk C D lambda P q]
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t10 q).1
          simpa only [Int.cast_mul] using hz
    · have hij' : i < j := lt_of_le_of_ne hij h₁
      by_cases h₂ : j = k
      · subst k
        by_cases h₃ : j = l
        · subst l
          have hq : (⟨(i, j, j, j), hij, le_rfl, le_rfl⟩ :
              WeakQuadruple C.s) = WeakQuadruple.ijjj i j hij'.le := by rfl
          rw [hq, quartic_relationCombination_ijjj C D lambda P i j hij']
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t9 i j hij')
          simpa only [Int.cast_add, Int.cast_neg, Int.cast_mul] using hz
        · have hjl : j < l := lt_of_le_of_ne hkl h₃
          let q : StrictTriple C.s := StrictTriple.mk i j l hij' hjl
          have hq : (⟨(i, j, j, l), hij, le_rfl, hkl⟩ :
              WeakQuadruple C.s) =
              WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2.le := by rfl
          rw [hq, quartic_relationCombination_ijjk C D lambda P q]
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t10 q).2.1
          simpa only [Int.cast_mul] using hz
      · have hjk' : j < k := lt_of_le_of_ne hjk h₂
        by_cases h₃ : k = l
        · subst l
          let q : StrictTriple C.s := StrictTriple.mk i j k hij' hjk'
          have hq : (⟨(i, j, k, k), hij, hjk, le_rfl⟩ :
              WeakQuadruple C.s) =
              WeakQuadruple.ijkk q.i q.j q.k q.2.1.le q.2.2.le := by rfl
          rw [hq, quartic_relationCombination_ijkk C D lambda P q]
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t10 q).2.2
          simpa only [Int.cast_mul] using hz
        · have hkl' : k < l := lt_of_le_of_ne hkl h₃
          have hq : (⟨(i, j, k, l), hij, hjk, hkl⟩ :
              WeakQuadruple C.s) =
              WeakQuadruple.mk i j k l hij'.le hjk'.le hkl'.le := by rfl
          rw [hq, quartic_relationCombination_distinct C D lambda P
            i j k l hij' hjk' hkl']
  constructor
  · rintro ⟨⟨i, j⟩, hij⟩ k
    by_cases h : i = j
    · subst j
      have hp : (⟨(i, i), hij⟩ : WeakPair C.s) = WeakPair.ii i := by rfl
      rw [hp, xxy_relationCombination_repeated C D lambda P i k]
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t11 i k)
      simpa only [Int.cast_sub, Int.cast_mul] using hz
    · have hij' : i < j := lt_of_le_of_ne hij h
      have hp : (⟨(i, j), hij⟩ : WeakPair C.s) =
          WeakPair.mk i j hij'.le := by rfl
      rw [hp, xxy_relationCombination_distinct C D lambda P i j hij' k]
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t12 i j hij' k)
      apply neg_eq_zero.mpr
      simpa only [Int.cast_add, Int.cast_sum, Int.cast_mul] using hz
  constructor
  · intro i l
    rw [xz_relationCombination]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t13 i l)
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_sum,
      Int.cast_mul] using hz
  · rintro ⟨⟨k, l⟩, hkl⟩
    by_cases h : k = l
    · subst l
      have hp : (⟨(k, k), hkl⟩ : WeakPair C.t) = WeakPair.ii k := by rfl
      rw [hp, yy_relationCombination_diag]
      exact neg_eq_zero.mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t14 k))
    · have hkl' : k < l := lt_of_le_of_ne hkl h
      have hp : (⟨(k, l), hkl⟩ : WeakPair C.t) =
          WeakPair.mk k l hkl'.le := by rfl
      rw [hp, yy_relationCombination_strict C D lambda P k l hkl']
      exact neg_eq_zero.mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hP.t15 k l hkl'))

theorem admissible_of_visibleCoordinatesZero
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t)
    (h : VisibleCoordinatesZero C D (relationCombination C D lambda P)) :
    AdmissibleExplicit C P := by
  classical
  rcases h with ⟨hcubic, hmixed, hquartic, hxxy, hxz, hyy⟩
  constructor
  · intro i
    have hz := hcubic (WeakTriple.iii i)
    rw [cubic_relationCombination_iii] at hz
    have hd : (C.d i : ℤ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two (C.d_ge_two i)))
    exact (mul_eq_zero.mp hz).resolve_left hd
  · intro i j hij
    have hz := hcubic (WeakTriple.iij i j hij)
    rw [cubic_relationCombination_iij] at hz
    exact hz
  · intro i j hij
    have hz := hcubic (WeakTriple.ijj i j hij)
    rw [cubic_relationCombination_ijj] at hz
    exact hz
  · intro q
    have hz := hcubic
      (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2.le)
    rw [cubic_relationCombination_strict] at hz
    exact hz
  · intro i k
    have hz := hmixed i k
    rw [mixed_relationCombination] at hz
    exact hz
  · intro i j hij
    have hz := hquartic (WeakQuadruple.iiij i j hij.le)
    rw [quartic_relationCombination_iiij C D lambda P i j hij] at hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hz
  · intro i j hij
    have hz := hquartic (WeakQuadruple.iijj i j hij.le)
    rw [quartic_relationCombination_iijj C D lambda P i j hij] at hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa only [Int.cast_add, Int.cast_mul] using hz
  · intro i j hij
    have hz := hquartic (WeakQuadruple.ijjj i j hij.le)
    rw [quartic_relationCombination_ijjj C D lambda P i j hij] at hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa only [Int.cast_add, Int.cast_neg, Int.cast_mul] using hz
  · intro q
    constructor
    · have hz := hquartic
        (WeakQuadruple.iijk q.i q.j q.k q.2.1.le q.2.2.le)
      rw [quartic_relationCombination_iijk C D lambda P q] at hz
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      simpa only [Int.cast_mul] using hz
    constructor
    · have hz := hquartic
        (WeakQuadruple.ijjk q.i q.j q.k q.2.1.le q.2.2.le)
      rw [quartic_relationCombination_ijjk C D lambda P q] at hz
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      simpa only [Int.cast_mul] using hz
    · have hz := hquartic
        (WeakQuadruple.ijkk q.i q.j q.k q.2.1.le q.2.2.le)
      rw [quartic_relationCombination_ijkk C D lambda P q] at hz
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      simpa only [Int.cast_mul] using hz
  · intro i k
    have hz := hxxy (WeakPair.ii i) k
    rw [xxy_relationCombination_repeated C D lambda P i k] at hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa only [Int.cast_sub, Int.cast_mul] using hz
  · intro i j hij k
    have hz := hxxy (WeakPair.mk i j hij.le) k
    rw [xxy_relationCombination_distinct C D lambda P i j hij k] at hz
    have hz' := neg_eq_zero.mp hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa only [Int.cast_add, Int.cast_sum, Int.cast_mul] using hz'
  · intro i l
    have hz := hxz i l
    rw [xz_relationCombination] at hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_sum,
      Int.cast_mul] using hz
  · intro k
    have hz := hyy (WeakPair.ii k)
    rw [yy_relationCombination_diag] at hz
    have hz' := neg_eq_zero.mp hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa only [Int.cast_sum, Int.cast_mul] using hz'
  · intro k l hkl
    have hz := hyy (WeakPair.mk k l hkl.le)
    rw [yy_relationCombination_strict C D lambda P k l hkl] at hz
    have hz' := neg_eq_zero.mp hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa only [Int.cast_add, Int.cast_sum, Int.cast_mul] using hz'

/-- The coordinate form of the arithmetic admissibility criterion `(T2)--(T15)`. -/
theorem admissibleExplicit_iff_visibleCoordinatesZero
    (lambda : Fin C.r → ℤ) (P : Parameters C.s C.t) :
    AdmissibleExplicit C P ↔
      VisibleCoordinatesZero C D (relationCombination C D lambda P) :=
  ⟨visibleCoordinatesZero_of_admissible C D lambda P,
    admissible_of_visibleCoordinatesZero C D lambda P⟩

end CyclicCoordinates

end Tahara
