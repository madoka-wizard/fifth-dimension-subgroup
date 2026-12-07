import Tahara.CentralCoordinates
import Tahara.Index
import Mathlib.Algebra.Module.ZMod

/-!
# The coordinate module used in Tahara's presentation

This is the explicit direct sum `E = E₃ ⊕ E₄` from Sections 11--12.
All index sets are finite, so finite products and finite direct sums agree.
The last component uses the proved cyclic decomposition of the actual
subgroup `γ₄`; no extra decomposition is assumed by the final theorem.
-/

namespace Tahara

variable {G : Type*} [Group G]

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

abbrev CubicCoordinates := WeakTriple C.s → ℤ
abbrev MixedCoordinates := Fin C.s → Fin C.t → ℤ
abbrev FreeZCoordinates := Fin C.r → ℤ

abbrev QuarticCoordinates :=
  (q : WeakQuadruple C.s) → ZMod (C.d q.i)

abbrev XXYCoordinates :=
  (p : WeakPair C.s) →
    (k : Fin C.t) → ZMod (Nat.gcd (C.d p.i) (C.e k))

abbrev XZCoordinates :=
  (i : Fin C.s) →
    (l : Fin C.r) → ZMod (Nat.gcd (C.d i) (C.f l))

abbrev YYCoordinates :=
  (p : WeakPair C.t) → ZMod (C.e p.i)

abbrev CentralCoordinates :=
  (m : Fin D.q) → ZMod (D.modulus m)

/-- The eight independent coordinate blocks of the presentation module. -/
abbrev CoordinateModule :=
  CubicCoordinates C × MixedCoordinates C × FreeZCoordinates C ×
    QuarticCoordinates C × XXYCoordinates C × XZCoordinates C ×
      YYCoordinates C × CentralCoordinates D

namespace CoordinateModule

def mk
    (c : CubicCoordinates C) (v : MixedCoordinates C)
    (t : FreeZCoordinates C) (q : QuarticCoordinates C)
    (m : XXYCoordinates C) (n : XZCoordinates C)
    (s : YYCoordinates C) (h : CentralCoordinates D) :
    CoordinateModule C D :=
  (c, v, t, q, m, n, s, h)

def cubic (e : CoordinateModule C D) : CubicCoordinates C := e.1
def mixed (e : CoordinateModule C D) : MixedCoordinates C := e.2.1
def freeZ (e : CoordinateModule C D) : FreeZCoordinates C := e.2.2.1
def quartic (e : CoordinateModule C D) : QuarticCoordinates C := e.2.2.2.1
def xxy (e : CoordinateModule C D) : XXYCoordinates C := e.2.2.2.2.1
def xz (e : CoordinateModule C D) : XZCoordinates C := e.2.2.2.2.2.1
def yy (e : CoordinateModule C D) : YYCoordinates C := e.2.2.2.2.2.2.1
def central (e : CoordinateModule C D) : CentralCoordinates D := e.2.2.2.2.2.2.2

@[ext]
theorem ext {e f : CoordinateModule C D}
    (hc : cubic C D e = cubic C D f)
    (hv : mixed C D e = mixed C D f)
    (ht : freeZ C D e = freeZ C D f)
    (hq : quartic C D e = quartic C D f)
    (hm : xxy C D e = xxy C D f)
    (hn : xz C D e = xz C D f)
    (hs : yy C D e = yy C D f)
    (hh : central C D e = central C D f) : e = f := by
  rcases e with ⟨c, v, t, q, m, n, s, h⟩
  rcases f with ⟨c', v', t', q', m', n', s', h'⟩
  simp only [cubic, mixed, freeZ, quartic, xxy, xz, yy, central] at *
  subst c'; subst v'; subst t'; subst q'; subst m'; subst n'; subst s'; subst h'
  rfl

@[simp] theorem cubic_mk
    (c : CubicCoordinates C) (v : MixedCoordinates C)
    (t : FreeZCoordinates C) (q : QuarticCoordinates C)
    (m : XXYCoordinates C) (n : XZCoordinates C)
    (s : YYCoordinates C) (h : CentralCoordinates D) :
    cubic C D (mk C D c v t q m n s h) = c := rfl

@[simp] theorem mixed_mk
    (c : CubicCoordinates C) (v : MixedCoordinates C)
    (t : FreeZCoordinates C) (q : QuarticCoordinates C)
    (m : XXYCoordinates C) (n : XZCoordinates C)
    (s : YYCoordinates C) (h : CentralCoordinates D) :
    mixed C D (mk C D c v t q m n s h) = v := rfl

@[simp] theorem freeZ_mk
    (c : CubicCoordinates C) (v : MixedCoordinates C)
    (t : FreeZCoordinates C) (q : QuarticCoordinates C)
    (m : XXYCoordinates C) (n : XZCoordinates C)
    (s : YYCoordinates C) (h : CentralCoordinates D) :
    freeZ C D (mk C D c v t q m n s h) = t := rfl

@[simp] theorem quartic_mk
    (c : CubicCoordinates C) (v : MixedCoordinates C)
    (t : FreeZCoordinates C) (q : QuarticCoordinates C)
    (m : XXYCoordinates C) (n : XZCoordinates C)
    (s : YYCoordinates C) (h : CentralCoordinates D) :
    quartic C D (mk C D c v t q m n s h) = q := rfl

@[simp] theorem xxy_mk
    (c : CubicCoordinates C) (v : MixedCoordinates C)
    (t : FreeZCoordinates C) (q : QuarticCoordinates C)
    (m : XXYCoordinates C) (n : XZCoordinates C)
    (s : YYCoordinates C) (h : CentralCoordinates D) :
    xxy C D (mk C D c v t q m n s h) = m := rfl

@[simp] theorem xz_mk
    (c : CubicCoordinates C) (v : MixedCoordinates C)
    (t : FreeZCoordinates C) (q : QuarticCoordinates C)
    (m : XXYCoordinates C) (n : XZCoordinates C)
    (s : YYCoordinates C) (h : CentralCoordinates D) :
    xz C D (mk C D c v t q m n s h) = n := rfl

@[simp] theorem yy_mk
    (c : CubicCoordinates C) (v : MixedCoordinates C)
    (t : FreeZCoordinates C) (q : QuarticCoordinates C)
    (m : XXYCoordinates C) (n : XZCoordinates C)
    (s : YYCoordinates C) (h : CentralCoordinates D) :
    yy C D (mk C D c v t q m n s h) = s := rfl

@[simp] theorem central_mk
    (c : CubicCoordinates C) (v : MixedCoordinates C)
    (t : FreeZCoordinates C) (q : QuarticCoordinates C)
    (m : XXYCoordinates C) (n : XZCoordinates C)
    (s : YYCoordinates C) (h : CentralCoordinates D) :
    central C D (mk C D c v t q m n s h) = h := rfl

noncomputable def cubicUnit (a : WeakTriple C.s) : CoordinateModule C D :=
  mk C D (Pi.single a 1) 0 0 0 0 0 0 0

noncomputable def mixedUnit (i : Fin C.s) (k : Fin C.t) :
    CoordinateModule C D :=
  mk C D 0 (Pi.single i (Pi.single k 1)) 0 0 0 0 0 0

noncomputable def freeZUnit (l : Fin C.r) : CoordinateModule C D :=
  mk C D 0 0 (Pi.single l 1) 0 0 0 0 0

noncomputable def quarticUnit (q : WeakQuadruple C.s) :
    CoordinateModule C D :=
  mk C D 0 0 0 (Pi.single q 1) 0 0 0 0

noncomputable def xxyUnit (p : WeakPair C.s) (k : Fin C.t) :
    CoordinateModule C D :=
  mk C D 0 0 0 0 (Pi.single p (Pi.single k 1)) 0 0 0

noncomputable def xzUnit (i : Fin C.s) (l : Fin C.r) :
    CoordinateModule C D :=
  mk C D 0 0 0 0 0 (Pi.single i (Pi.single l 1)) 0 0

noncomputable def yyUnit (p : WeakPair C.t) : CoordinateModule C D :=
  mk C D 0 0 0 0 0 0 (Pi.single p 1) 0

theorem zsmul_one_zmod_eq_zero_of_dvd {m n : ℕ} (h : m ∣ n) :
    (n : ℤ) • (1 : ZMod m) = 0 := by
  rw [Int.smul_one_eq_cast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n m).mpr (by exact_mod_cast h)

theorem quarticUnit_annihilated_of_dvd (q : WeakQuadruple C.s) (n : ℕ)
    (h : C.d q.i ∣ n) :
    (n : ℤ) • quarticUnit C D q = 0 := by
  have hfun : (n : ℤ) •
      (Pi.single q (1 : ZMod (C.d q.i)) : QuarticCoordinates C) = 0 := by
    funext a
    by_cases ha : a = q
    · subst a
      simp [zsmul_one_zmod_eq_zero_of_dvd h]
    · simp [ha]
  simp [quarticUnit, mk, hfun]

theorem xxyUnit_annihilated_of_dvd (p : WeakPair C.s) (k : Fin C.t)
    (n : ℕ) (h : Nat.gcd (C.d p.i) (C.e k) ∣ n) :
    (n : ℤ) • xxyUnit C D p k = 0 := by
  have hfun : (n : ℤ) •
      (Pi.single p (Pi.single k
        (1 : ZMod (Nat.gcd (C.d p.i) (C.e k)))) : XXYCoordinates C) = 0 := by
    funext a b
    by_cases ha : a = p
    · subst a
      by_cases hb : b = k
      · subst b
        simp [zsmul_one_zmod_eq_zero_of_dvd h]
      · simp [hb]
    · simp [ha]
  simp [xxyUnit, mk, hfun]

theorem xzUnit_annihilated_of_dvd (i : Fin C.s) (l : Fin C.r)
    (n : ℕ) (h : Nat.gcd (C.d i) (C.f l) ∣ n) :
    (n : ℤ) • xzUnit C D i l = 0 := by
  have hfun : (n : ℤ) •
      (Pi.single i (Pi.single l
        (1 : ZMod (Nat.gcd (C.d i) (C.f l)))) : XZCoordinates C) = 0 := by
    funext a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = l
      · subst b
        simp [zsmul_one_zmod_eq_zero_of_dvd h]
      · simp [hb]
    · simp [ha]
  simp [xzUnit, mk, hfun]

theorem yyUnit_annihilated_of_dvd (p : WeakPair C.t) (n : ℕ)
    (h : C.e p.i ∣ n) :
    (n : ℤ) • yyUnit C D p = 0 := by
  have hfun : (n : ℤ) •
      (Pi.single p (1 : ZMod (C.e p.i)) : YYCoordinates C) = 0 := by
    funext a
    by_cases ha : a = p
    · subst a
      simp [zsmul_one_zmod_eq_zero_of_dvd h]
    · simp [ha]
  simp [yyUnit, mk, hfun]

/-- Cyclic coordinates of an actual fourth-layer group element. -/
noncomputable def centralCoordinatesOf (h : gamma G 4) : CentralCoordinates D :=
  fun m => Multiplicative.toAdd (D.equiv h m)

/-- The last-summand inclusion `ι : γ₄ → E`. -/
noncomputable def centralElement (h : gamma G 4) : CoordinateModule C D :=
  mk C D 0 0 0 0 0 0 0 (centralCoordinatesOf D h)

@[simp]
theorem centralCoordinatesOf_one :
    centralCoordinatesOf D (1 : gamma G 4) = 0 := by
  funext m
  simp [centralCoordinatesOf]

@[simp]
theorem centralCoordinatesOf_mul (h h' : gamma G 4) :
    centralCoordinatesOf D (h * h') =
      centralCoordinatesOf D h + centralCoordinatesOf D h' := by
  funext m
  simp [centralCoordinatesOf]

@[simp]
theorem centralElement_one :
    centralElement C D (1 : gamma G 4) = 0 := by
  simp [centralElement, mk]

@[simp]
theorem centralElement_mul (h h' : gamma G 4) :
    centralElement C D (h * h') =
      centralElement C D h + centralElement C D h' := by
  simp [centralElement, mk]

@[simp]
theorem centralElement_inv (h : gamma G 4) :
    centralElement C D h⁻¹ = -centralElement C D h := by
  have hm := centralElement_mul C D h h⁻¹
  simp at hm
  apply eq_neg_of_add_eq_zero_left
  simpa [add_comm] using hm.symm

@[simp]
theorem centralElement_pow (h : gamma G 4) (n : ℕ) :
    centralElement C D (h ^ n) = n • centralElement C D h := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, centralElement_mul, ih]
      rw [succ_nsmul]

theorem centralGeneratorElement_annihilated (m : Fin D.q) :
    (D.modulus m : ℤ) •
      centralElement C D (D.generator m) = 0 := by
  have hp : D.generator m ^ D.modulus m = 1 := by
    apply D.equiv.injective
    rw [map_pow, GammaFourCoordinates.generator, D.equiv.apply_symm_apply]
    ext j
    by_cases hj : j = m
    · subst j
      simp []
    · simp [hj]
  rw [natCast_zsmul]
  rw [← centralElement_pow, hp, centralElement_one]

/-- Additive form of the actual central-coordinate inclusion. -/
noncomputable def centralElementHom :
    Additive (gamma G 4) →+ CoordinateModule C D where
  toFun h := centralElement C D h.toMul
  map_zero' := centralElement_one C D
  map_add' h h' := centralElement_mul C D h.toMul h'.toMul

end CoordinateModule

end CyclicCoordinates

end Tahara
