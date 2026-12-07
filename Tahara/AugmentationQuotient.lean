import Tahara.WeightedIdentities
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The degree-three augmentation quotient

This file constructs the actual quotient `I³ / I⁵` and the map

`θ₃ : Additive (γ₃ G) →+ I³ / I⁵`,  `g ↦ (g - 1) mod I⁵`.

The homomorphism assertion does not require the class-four hypothesis: for
`g, h ∈ γ₃`, the defect

`δ(gh) - δ(g) - δ(h) = δ(g)δ(h)`

lies in `I⁶`, hence in `I⁵`.
-/

namespace Tahara

variable (G : Type*) [Group G]

noncomputable section

/-- The fifth augmentation power, regarded as a submodule of the third. -/
def I5InI3 : Submodule ℤ (AugPow G 3) :=
  (AugPow G 5).comap (AugPow G 3).subtype

/-- The quotient `I³ / I⁵`. -/
abbrev AugQuotient35 := (AugPow G 3) ⧸ I5InI3 G

/-- `g - 1`, regarded as an element of `I³`, for `g ∈ γ₃(G)`. -/
def deltaGamma3 (g : gamma G 3) : AugPow G 3 :=
  ⟨delta G g, delta_gamma_mem 3 g.2⟩

@[simp]
theorem coe_deltaGamma3 (g : gamma G 3) :
    (deltaGamma3 G g : ZG G) = delta G g :=
  rfl

theorem I5InI3_mkQ_eq_iff {x y : AugPow G 3} :
    (I5InI3 G).mkQ x = (I5InI3 G).mkQ y ↔
      ((x - y : AugPow G 3) : ZG G) ∈ AugPow G 5 := by
  change (Submodule.Quotient.mk x : AugQuotient35 G) =
      Submodule.Quotient.mk y ↔ _
  rw [Submodule.Quotient.eq]
  rfl

/-- Multiplicative presentation of `θ₃`; the target multiplication is addition
in `I³ / I⁵`. -/
def theta3Multiplicative : gamma G 3 →* Multiplicative (AugQuotient35 G) where
  toFun g := Multiplicative.ofAdd ((I5InI3 G).mkQ (deltaGamma3 G g))
  map_one' := by
    apply Multiplicative.ext
    simp [deltaGamma3]
    exact Submodule.zero_mem _
  map_mul' a b := by
    apply Multiplicative.ext
    change (I5InI3 G).mkQ (deltaGamma3 G (a * b)) =
      (I5InI3 G).mkQ (deltaGamma3 G a) +
        (I5InI3 G).mkQ (deltaGamma3 G b)
    rw [← LinearMap.map_add]
    rw [I5InI3_mkQ_eq_iff]
    change delta G ((a : G) * (b : G)) -
        (delta G (a : G) + delta G (b : G)) ∈ AugPow G 5
    have ha : delta G (a : G) ∈ AugPow G 3 := delta_gamma_mem 3 a.2
    have hb : delta G (b : G) ∈ AugPow G 3 := delta_gamma_mem 3 b.2
    have hab : delta G (a : G) * delta G (b : G) ∈ AugPow G (3 + 3) :=
      mul_mem_AugPow G (by omega) (by omega) ha hb
    have hab5 : delta G (a : G) * delta G (b : G) ∈ AugPow G 5 :=
      AugPow_antitone_of_pos G (by omega) (by omega) hab
    rw [delta_mul]
    simpa only [add_sub_cancel_left] using hab5

/-- The degree-three Magnus map `γ₃(G) → I³/I⁵`, written additively. -/
def theta3 : Additive (gamma G 3) →+ AugQuotient35 G :=
  (theta3Multiplicative G).toAdditiveLeft

@[simp]
theorem theta3_apply (g : gamma G 3) :
    theta3 G (Additive.ofMul g) = (I5InI3 G).mkQ (deltaGamma3 G g) :=
  rfl

theorem theta3_eq_zero_iff (g : gamma G 3) :
    theta3 G (Additive.ofMul g) = 0 ↔ delta G (g : G) ∈ AugPow G 5 := by
  change (Submodule.Quotient.mk (deltaGamma3 G g) : AugQuotient35 G) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

end

end Tahara
