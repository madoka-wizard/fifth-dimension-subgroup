import Tahara.Index
import Tahara.GroupRing
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Nat.Choose.Sum

/-! Cyclic coordinates, Tahara's word, and the admissibility conditions. -/

namespace Tahara

variable {G : Type*} [Group G]

/-- The paper's commutator convention: `[a,b] = a⁻¹b⁻¹ab`. -/
def commR (a b : G) : G := a⁻¹ * b⁻¹ * a * b

/-- Paper indexing: `gamma 1 = G`, while Mathlib's lower central series starts at zero. -/
def gamma (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  lowerCentralSeries G (n - 1)

/-- Equality modulo a subgroup, written without choosing quotient representatives. -/
def EqMod (H : Subgroup G) (a b : G) : Prop :=
  a * b⁻¹ ∈ H

/-- A deterministic product over a finite linearly ordered index type. -/
def orderedProduct {ι M : Type*} [Fintype ι] [LinearOrder ι] [Monoid M]
    (f : ι → M) : M :=
  ((Finset.univ.sort (· ≤ ·)).map f).prod

@[simp]
theorem orderedProduct_empty {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [IsEmpty ι] [Monoid M] (f : ι → M) : orderedProduct f = 1 := by
  simp [orderedProduct]

/-- The cyclic coordinate data fixed in Sections 1--2 of the proof. -/
structure CyclicCoordinates (G : Type*) [Group G] where
  s : ℕ
  t : ℕ
  r : ℕ
  x : Fin s → G
  y : Fin t → G
  z : Fin r → G
  d : Fin s → ℕ
  e : Fin t → ℕ
  f : Fin r → ℕ
  d_ge_two : ∀ i, 2 ≤ d i
  e_ge_two : ∀ k, 2 ≤ e k
  f_ge_two : ∀ l, 2 ≤ f l
  d_dvd_of_le : ∀ {i j}, i ≤ j → d i ∣ d j
  e_dvd_of_le : ∀ {k l}, k ≤ l → e k ∣ e l
  f_dvd_of_le : ∀ {k l}, k ≤ l → f k ∣ f l
  y_mem : ∀ k, y k ∈ gamma G 2
  z_mem : ∀ l, z l ∈ gamma G 3
  x_power_mem : ∀ i, x i ^ d i ∈ gamma G 2
  y_power_mem : ∀ k, y k ^ e k ∈ gamma G 3
  z_power_mem : ∀ l, z l ^ f l ∈ gamma G 4
  x_coordinates : ∀ g : G, ∃! a : (i : Fin s) → Fin (d i),
    EqMod (gamma G 2) g (orderedProduct fun i => x i ^ (a i).val)
  y_coordinates : ∀ g : gamma G 2, ∃! a : (k : Fin t) → Fin (e k),
    EqMod (gamma G 3) (g : G) (orderedProduct fun k => y k ^ (a k).val)
  z_coordinates : ∀ g : gamma G 3, ∃! a : (l : Fin r) → Fin (f l),
    EqMod (gamma G 4) (g : G) (orderedProduct fun l => z l ^ (a l).val)
  b : Fin s → Fin t → ℤ
  c : Fin s → Fin r → ℤ
  deltaCoeff : Fin t → Fin r → ℤ
  alpha : Fin s → Fin s → Fin r → ℤ
  b_nonneg : ∀ i k, 0 ≤ b i k
  b_lt : ∀ i k, b i k < e k
  c_nonneg : ∀ i l, 0 ≤ c i l
  c_lt : ∀ i l, c i l < f l
  delta_nonneg : ∀ k l, 0 ≤ deltaCoeff k l
  delta_lt : ∀ k l, deltaCoeff k l < f l
  alpha_nonneg : ∀ i j l, 0 ≤ alpha i j l
  alpha_lt : ∀ i j l, alpha i j l < f l
  alpha_diag : ∀ i l, alpha i i l = 0
  structure_x : ∀ i,
    EqMod (gamma G 4) (x i ^ d i)
      (orderedProduct (fun k => y k ^ b i k) *
       orderedProduct (fun l => z l ^ c i l))
  structure_y : ∀ k,
    EqMod (gamma G 4) (y k ^ e k)
      (orderedProduct fun l => z l ^ deltaCoeff k l)
  structure_comm : ∀ p : StrictPair s,
    EqMod (gamma G 4) (commR (x p.i ^ d p.i) (x p.j))
      (orderedProduct fun l => z l ^ alpha p.i p.j l)

namespace CyclicCoordinates

def dRatio (C : CyclicCoordinates G) (i j : Fin C.s) : ℕ := C.d j / C.d i

theorem d_mul_dRatio {C : CyclicCoordinates G} {i j : Fin C.s} (h : i ≤ j) :
    C.d i * C.dRatio i j = C.d j := by
  exact Nat.mul_div_cancel' (C.d_dvd_of_le h)

end CyclicCoordinates

/-- The six integer coefficient families in Tahara's word and relations.

The index types encode the inequalities carried by the subscripts:
`u` uses strict pairs, `v` and `v'` are mixed X/Y coefficients, and
`w`, `w'`, `w''` use the three ordered variants of triple indices. -/
@[ext]
structure Parameters (s t : ℕ) where
  /-- Coefficients indexed by strict pairs of X-generators. -/
  u : StrictPair s → ℤ
  /-- First mixed family, indexed by an X- and a Y-generator. -/
  v : Fin s → Fin t → ℤ
  /-- Second mixed family, indexed by an X- and a Y-generator. -/
  v' : Fin s → Fin t → ℤ
  /-- Triple coefficients with weak inequalities `i ≤ j ≤ k`. -/
  w : WeakTriple s → ℤ
  /-- Triple coefficients with inequalities `i < j ≤ k`. -/
  w' : PrimeTriple s → ℤ
  /-- Triple coefficients with inequalities `i ≤ j < k`. -/
  w'' : DoublePrimeTriple s → ℤ

namespace Parameters

instance (s t : ℕ) : Zero (Parameters s t) where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

instance (s t : ℕ) : Neg (Parameters s t) where
  neg P := ⟨-P.u, -P.v, -P.v', -P.w, -P.w', -P.w''⟩

instance (s t : ℕ) : Add (Parameters s t) where
  add P Q := ⟨P.u + Q.u, P.v + Q.v, P.v' + Q.v', P.w + Q.w,
    P.w' + Q.w', P.w'' + Q.w''⟩

end Parameters

def binomZ (n k : ℕ) : ℤ := (Nat.choose n k : ℤ)

/-- The ordered group word (T1), using integer powers where the paper does. -/
def taharaWord (C : CyclicCoordinates G) (P : Parameters C.s C.t) : G :=
  orderedProduct (fun p : StrictPair C.s =>
      commR (C.x p.i ^ (P.u p * (C.d p.j : ℤ))) (C.x p.j)) *
  orderedProduct (fun q : Fin C.s ×ₗ StrictPair C.t =>
      let q' := ofLex q
      let i := q'.1
      let k := q'.2.i
      let l := q'.2.j
      commR (C.y l) (C.y k) ^ (C.b i l * P.v i k)) *
  orderedProduct (fun q : WeakTriple C.s =>
      commR (commR (C.x q.i ^ C.d q.i) (C.x q.j)) (C.x q.k) ^ P.w q)

/-- The fourteen explicit arithmetic conditions (T2)--(T15). -/
structure AdmissibleExplicit (C : CyclicCoordinates G) (P : Parameters C.s C.t) : Prop where
  t2 : ∀ i : Fin C.s, P.w (WeakTriple.iii i) = 0
  t3 : ∀ (i j : Fin C.s) (hij : i < j),
    P.u (StrictPair.mk i j hij) * (C.dRatio i j : ℤ) * binomZ (C.d i) 2 +
      (C.d i : ℤ) * P.w (WeakTriple.iij i j hij) +
      (C.d j : ℤ) * P.w'' (DoublePrimeTriple.iij i j hij) = 0
  t4 : ∀ (i j : Fin C.s) (hij : i < j),
    -P.u (StrictPair.mk i j hij) * binomZ (C.d j) 2 +
      (C.d i : ℤ) * P.w (WeakTriple.ijj i j hij) +
      (C.d j : ℤ) * P.w' (PrimeTriple.ijj i j hij) = 0
  t5 : ∀ q : StrictTriple C.s,
    (C.d q.i : ℤ) * P.w (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2.le) +
      (C.d q.j : ℤ) * P.w' (PrimeTriple.mk q.i q.j q.k q.2.1 q.2.2.le) +
      (C.d q.k : ℤ) * P.w'' (DoublePrimeTriple.mk q.i q.j q.k q.2.1.le q.2.2) = 0
  t6 : ∀ (i : Fin C.s) (k : Fin C.t),
    (∑ h : Fin C.s, if hih : i < h then
        P.u (StrictPair.mk i h hih) * C.b h k else 0) -
      (∑ h : Fin C.s, if hhi : h < i then
        P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) * C.b h k else 0) +
      (C.d i : ℤ) * P.v i k + (C.e k : ℤ) * P.v' i k = 0
  t7 : ∀ (i j : Fin C.s) (hij : i < j),
    (C.d i : ℤ) ∣
      P.u (StrictPair.mk i j hij) * (C.dRatio i j : ℤ) * binomZ (C.d i) 3 +
        P.w (WeakTriple.iij i j hij) * binomZ (C.d i) 2
  t8 : ∀ (i j : Fin C.s) (hij : i < j),
    (C.d i : ℤ) ∣
      P.w (WeakTriple.ijj i j hij) * binomZ (C.d i) 2 +
        P.w'' (DoublePrimeTriple.iij i j hij) * binomZ (C.d j) 2
  t9 : ∀ (i j : Fin C.s) (hij : i < j),
    (C.d i : ℤ) ∣
      -P.u (StrictPair.mk i j hij) * binomZ (C.d j) 3 +
        P.w' (PrimeTriple.ijj i j hij) * binomZ (C.d j) 2
  t10 : ∀ q : StrictTriple C.s,
    ((C.d q.i : ℤ) ∣
      P.w (WeakTriple.mk q.i q.j q.k q.2.1.le q.2.2.le) * binomZ (C.d q.i) 2) ∧
    ((C.d q.i : ℤ) ∣
      P.w' (PrimeTriple.mk q.i q.j q.k q.2.1 q.2.2.le) * binomZ (C.d q.j) 2) ∧
    ((C.d q.i : ℤ) ∣
      P.w'' (DoublePrimeTriple.mk q.i q.j q.k q.2.1.le q.2.2) * binomZ (C.d q.k) 2)
  t11 : ∀ (i : Fin C.s) (k : Fin C.t),
    (Nat.gcd (C.d i) (C.e k) : ℤ) ∣
      P.v i k * binomZ (C.d i) 2 -
        (∑ h : Fin C.s, if hhi : h ≤ i then
          P.w (WeakTriple.hii h i hhi) * C.b h k else 0) -
        (∑ h : Fin C.s, if hih : i < h then
          P.w'' (DoublePrimeTriple.iih i h hih) * C.b h k else 0)
  t12 : ∀ (i j : Fin C.s) (hij : i < j) (k : Fin C.t),
    (Nat.gcd (C.d i) (C.e k) : ℤ) ∣
      (∑ h : Fin C.s, if hhi : h ≤ i then
        P.w (WeakTriple.mk h i j hhi hij.le) * C.b h k else 0) +
      (∑ h : Fin C.s, if h₁ : i < h then if h₂ : h ≤ j then
        P.w' (PrimeTriple.mk i h j h₁ h₂) * C.b h k else 0 else 0) +
      (∑ h : Fin C.s, if hjh : j < h then
        P.w'' (DoublePrimeTriple.mk i j h hij.le hjh) * C.b h k else 0)
  t13 : ∀ (i : Fin C.s) (l : Fin C.r),
    (Nat.gcd (C.d i) (C.f l) : ℤ) ∣
      -(∑ h : Fin C.s, if hhi : h < i then
        P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) * C.alpha h i l else 0) +
      (∑ h : Fin C.s, if hih : i < h then
        P.u (StrictPair.mk i h hih) * C.c h l else 0) -
      (∑ h : Fin C.s, if hhi : h < i then
        P.u (StrictPair.mk h i hhi) * (C.dRatio h i : ℤ) * C.c h l else 0) -
      (∑ k : Fin C.t, P.v' i k * C.deltaCoeff k l) -
      (∑ g : Fin C.s, ∑ h : Fin C.s,
        if hgi : g ≤ i then if hih : i ≤ h then
          P.w (WeakTriple.mk g i h hgi hih) * C.alpha g h l else 0 else 0) -
      (∑ g : Fin C.s, ∑ h : Fin C.s,
        if hgh : g ≤ h then if hhi : h ≤ i then
          P.w (WeakTriple.mk g h i hgh hhi) * C.alpha g h l else 0 else 0) -
      (∑ g : Fin C.s, ∑ h : Fin C.s,
        if hig : i < g then if hgh : g ≤ h then
          P.w' (PrimeTriple.mk i g h hig hgh) * C.alpha g h l else 0 else 0)
  t14 : ∀ k : Fin C.t,
    (C.e k : ℤ) ∣ ∑ i : Fin C.s, P.v i k * C.b i k
  t15 : ∀ (k l : Fin C.t) (_hkl : k < l),
    (C.e k : ℤ) ∣
      (∑ i : Fin C.s, P.v i k * C.b i l) +
      (∑ i : Fin C.s, P.v i l * C.b i k)

def TheoremStatement (C : CyclicCoordinates G) : Prop :=
  gamma G 5 = ⊥ →
    ∀ g : G, D5 G g ↔
      ∃ P : Parameters C.s C.t, AdmissibleExplicit C P ∧ taharaWord C P = g

end Tahara
