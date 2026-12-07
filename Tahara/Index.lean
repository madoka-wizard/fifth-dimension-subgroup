import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Prod.Lex

/-!
# Finite index types used in Tahara's formula

The paper uses several different inequality patterns for triples.  Keeping
them as distinct finite types makes ill-formed subscripts unrepresentable.
-/

namespace Tahara

def StrictPair (n : ℕ) :=
  {p : Fin n × Fin n // p.1 < p.2}

def WeakPair (n : ℕ) :=
  {p : Fin n × Fin n // p.1 ≤ p.2}

def WeakTriple (n : ℕ) :=
  {p : Fin n × Fin n × Fin n // p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2}

def PrimeTriple (n : ℕ) :=
  {p : Fin n × Fin n × Fin n // p.1 < p.2.1 ∧ p.2.1 ≤ p.2.2}

def DoublePrimeTriple (n : ℕ) :=
  {p : Fin n × Fin n × Fin n // p.1 ≤ p.2.1 ∧ p.2.1 < p.2.2}

def StrictTriple (n : ℕ) :=
  {p : Fin n × Fin n × Fin n // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

def WeakQuadruple (n : ℕ) :=
  {p : Fin n × Fin n × Fin n × Fin n //
    p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2}

instance (n : ℕ) : Fintype (StrictPair n) := Subtype.fintype _
instance (n : ℕ) : Fintype (WeakPair n) := Subtype.fintype _
instance (n : ℕ) : Fintype (WeakTriple n) := Subtype.fintype _
instance (n : ℕ) : Fintype (PrimeTriple n) := Subtype.fintype _
instance (n : ℕ) : Fintype (DoublePrimeTriple n) := Subtype.fintype _
instance (n : ℕ) : Fintype (StrictTriple n) := Subtype.fintype _
instance (n : ℕ) : Fintype (WeakQuadruple n) := Subtype.fintype _

private def pairLex {n : ℕ} (p : Fin n × Fin n) : Fin n ×ₗ Fin n :=
  toLex p

private theorem pairLex_injective {n : ℕ} : Function.Injective (@pairLex n) :=
  toLex.injective

private def tripleLex {n : ℕ} (p : Fin n × Fin n × Fin n) :
    Fin n ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (p.1, toLex p.2)

private theorem tripleLex_injective {n : ℕ} : Function.Injective (@tripleLex n) := by
  intro p q h
  have hp := toLex.injective h
  apply Prod.ext (congrArg Prod.fst hp)
  exact toLex.injective (congrArg Prod.snd hp)

private def quadrupleLex {n : ℕ} (p : Fin n × Fin n × Fin n × Fin n) :
    Fin n ×ₗ (Fin n ×ₗ (Fin n ×ₗ Fin n)) :=
  toLex (p.1, toLex (p.2.1, toLex p.2.2))

private theorem quadrupleLex_injective {n : ℕ} :
    Function.Injective (@quadrupleLex n) := by
  intro p q h
  have hp := toLex.injective h
  apply Prod.ext (congrArg Prod.fst hp)
  have ht := toLex.injective (congrArg Prod.snd hp)
  apply Prod.ext (congrArg Prod.fst ht)
  exact toLex.injective (congrArg Prod.snd ht)

private theorem subtype_pairLex_injective {n : ℕ} {p : Fin n × Fin n → Prop} :
    Function.Injective (fun x : Subtype p => pairLex x.1) := by
  intro x y h
  exact Subtype.ext (pairLex_injective h)

private theorem subtype_tripleLex_injective {n : ℕ}
    {p : Fin n × Fin n × Fin n → Prop} :
    Function.Injective (fun x : Subtype p => tripleLex x.1) := by
  intro x y h
  exact Subtype.ext (tripleLex_injective h)

private theorem subtype_quadrupleLex_injective {n : ℕ}
    {p : Fin n × Fin n × Fin n × Fin n → Prop} :
    Function.Injective (fun x : Subtype p => quadrupleLex x.1) := by
  intro x y h
  exact Subtype.ext (quadrupleLex_injective h)

instance (n : ℕ) : LinearOrder (StrictPair n) :=
  LinearOrder.lift' (fun p => pairLex p.1) subtype_pairLex_injective

instance (n : ℕ) : LinearOrder (WeakPair n) :=
  LinearOrder.lift' (fun p => pairLex p.1) subtype_pairLex_injective

instance (n : ℕ) : LinearOrder (WeakTriple n) :=
  LinearOrder.lift' (fun p => tripleLex p.1) subtype_tripleLex_injective

instance (n : ℕ) : LinearOrder (PrimeTriple n) :=
  LinearOrder.lift' (fun p => tripleLex p.1) subtype_tripleLex_injective

instance (n : ℕ) : LinearOrder (DoublePrimeTriple n) :=
  LinearOrder.lift' (fun p => tripleLex p.1) subtype_tripleLex_injective

instance (n : ℕ) : LinearOrder (StrictTriple n) :=
  LinearOrder.lift' (fun p => tripleLex p.1) subtype_tripleLex_injective

instance (n : ℕ) : LinearOrder (WeakQuadruple n) :=
  LinearOrder.lift' (fun p => quadrupleLex p.1) subtype_quadrupleLex_injective

namespace StrictPair

def i {n : ℕ} (p : StrictPair n) : Fin n := p.1.1
def j {n : ℕ} (p : StrictPair n) : Fin n := p.1.2

theorem i_lt_j {n : ℕ} (p : StrictPair n) : p.i < p.j := p.2

def mk {n : ℕ} (i j : Fin n) (h : i < j) : StrictPair n := ⟨(i, j), h⟩

end StrictPair

namespace WeakPair

def i {n : ℕ} (p : WeakPair n) : Fin n := p.1.1
def j {n : ℕ} (p : WeakPair n) : Fin n := p.1.2

theorem i_le_j {n : ℕ} (p : WeakPair n) : p.i ≤ p.j := p.2

def mk {n : ℕ} (i j : Fin n) (h : i ≤ j) : WeakPair n := ⟨(i, j), h⟩

def ii {n : ℕ} (i : Fin n) : WeakPair n := mk i i le_rfl

end WeakPair

namespace WeakTriple

def i {n : ℕ} (p : WeakTriple n) : Fin n := p.1.1
def j {n : ℕ} (p : WeakTriple n) : Fin n := p.1.2.1
def k {n : ℕ} (p : WeakTriple n) : Fin n := p.1.2.2

def mk {n : ℕ} (i j k : Fin n) (hij : i ≤ j) (hjk : j ≤ k) : WeakTriple n :=
  ⟨(i, j, k), hij, hjk⟩

def iii {n : ℕ} (i : Fin n) : WeakTriple n := mk i i i le_rfl le_rfl

def iij {n : ℕ} (i j : Fin n) (h : i < j) : WeakTriple n :=
  mk i i j le_rfl h.le

def ijj {n : ℕ} (i j : Fin n) (h : i < j) : WeakTriple n :=
  mk i j j h.le le_rfl

def hii {n : ℕ} (h i : Fin n) (hi : h ≤ i) : WeakTriple n :=
  mk h i i hi le_rfl

end WeakTriple

namespace PrimeTriple

def i {n : ℕ} (p : PrimeTriple n) : Fin n := p.1.1
def j {n : ℕ} (p : PrimeTriple n) : Fin n := p.1.2.1
def k {n : ℕ} (p : PrimeTriple n) : Fin n := p.1.2.2

def mk {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j ≤ k) : PrimeTriple n :=
  ⟨(i, j, k), hij, hjk⟩

def ijj {n : ℕ} (i j : Fin n) (h : i < j) : PrimeTriple n :=
  mk i j j h le_rfl

end PrimeTriple

namespace DoublePrimeTriple

def i {n : ℕ} (p : DoublePrimeTriple n) : Fin n := p.1.1
def j {n : ℕ} (p : DoublePrimeTriple n) : Fin n := p.1.2.1
def k {n : ℕ} (p : DoublePrimeTriple n) : Fin n := p.1.2.2

def mk {n : ℕ} (i j k : Fin n) (hij : i ≤ j) (hjk : j < k) :
    DoublePrimeTriple n :=
  ⟨(i, j, k), hij, hjk⟩

def iij {n : ℕ} (i j : Fin n) (h : i < j) : DoublePrimeTriple n :=
  mk i i j le_rfl h

def iih {n : ℕ} (i h : Fin n) (hi : i < h) : DoublePrimeTriple n :=
  mk i i h le_rfl hi

end DoublePrimeTriple

namespace StrictTriple

def i {n : ℕ} (p : StrictTriple n) : Fin n := p.1.1
def j {n : ℕ} (p : StrictTriple n) : Fin n := p.1.2.1
def k {n : ℕ} (p : StrictTriple n) : Fin n := p.1.2.2

def mk {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) : StrictTriple n :=
  ⟨(i, j, k), hij, hjk⟩

end StrictTriple

namespace WeakQuadruple

def i {n : ℕ} (p : WeakQuadruple n) : Fin n := p.1.1
def j {n : ℕ} (p : WeakQuadruple n) : Fin n := p.1.2.1
def k {n : ℕ} (p : WeakQuadruple n) : Fin n := p.1.2.2.1
def l {n : ℕ} (p : WeakQuadruple n) : Fin n := p.1.2.2.2

def mk {n : ℕ} (i j k l : Fin n)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) : WeakQuadruple n :=
  ⟨(i, j, k, l), hij, hjk, hkl⟩

def iiij {n : ℕ} (i j : Fin n) (h : i ≤ j) : WeakQuadruple n :=
  mk i i i j le_rfl le_rfl h

def iijj {n : ℕ} (i j : Fin n) (h : i ≤ j) : WeakQuadruple n :=
  mk i i j j le_rfl h le_rfl

def ijjj {n : ℕ} (i j : Fin n) (h : i ≤ j) : WeakQuadruple n :=
  mk i j j j h le_rfl le_rfl

def iijk {n : ℕ} (i j k : Fin n) (hij : i ≤ j) (hjk : j ≤ k) :
    WeakQuadruple n := mk i i j k le_rfl hij hjk

def ijjk {n : ℕ} (i j k : Fin n) (hij : i ≤ j) (hjk : j ≤ k) :
    WeakQuadruple n := mk i j j k hij le_rfl hjk

def ijkk {n : ℕ} (i j k : Fin n) (hij : i ≤ j) (hjk : j ≤ k) :
    WeakQuadruple n := mk i j k k hij hjk le_rfl

end WeakQuadruple

end Tahara
