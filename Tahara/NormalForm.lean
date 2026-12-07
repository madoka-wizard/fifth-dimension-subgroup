import Tahara.GroupCalculus
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Complete bounded group coordinates

The layerwise `∃!` assumptions in `CyclicCoordinates` are assembled here into
an actual equivalence.  The normal word is written from the deepest layer to
the shallowest,

`h₄ · Z(c) · Y(b) · X(a)`.

With this orientation each successive remainder is obtained by exact right
cancellation, so no collection theorem or quotient presentation is hidden in
the construction.
-/

namespace Tahara

variable {G : Type*} [Group G]

theorem orderedProduct_mem (H : Subgroup G) {ι : Type*} [Fintype ι]
    [LinearOrder ι] (f : ι → G) (hf : ∀ i, f i ∈ H) :
    orderedProduct f ∈ H := by
  apply H.list_prod_mem
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _hi, rfl⟩
  exact hf i

namespace CyclicCoordinates

variable (C : CyclicCoordinates G)

abbrev XExponent := (i : Fin C.s) → Fin (C.d i)
abbrev YExponent := (k : Fin C.t) → Fin (C.e k)
abbrev ZExponent := (l : Fin C.r) → Fin (C.f l)

def xWord (a : XExponent C) : G :=
  orderedProduct fun i => C.x i ^ (a i).val

def yWord (a : YExponent C) : G :=
  orderedProduct fun k => C.y k ^ (a k).val

def zWord (a : ZExponent C) : G :=
  orderedProduct fun l => C.z l ^ (a l).val

theorem yWord_mem_gamma2 (a : YExponent C) : yWord C a ∈ gamma G 2 := by
  apply orderedProduct_mem
  intro k
  exact (gamma G 2).pow_mem (C.y_mem k) _

theorem zWord_mem_gamma3 (a : ZExponent C) : zWord C a ∈ gamma G 3 := by
  apply orderedProduct_mem
  intro l
  exact (gamma G 3).pow_mem (C.z_mem l) _

theorem zWord_mem_gamma2 (a : ZExponent C) : zWord C a ∈ gamma G 2 :=
  gamma_antitone (G := G) (by omega : 2 ≤ 3) (zWord_mem_gamma3 C a)

noncomputable def xExponent (g : G) : XExponent C :=
  Classical.choose (C.x_coordinates g)

theorem xExponent_spec (g : G) :
    EqMod (gamma G 2) g (xWord C (xExponent C g)) :=
  (Classical.choose_spec (C.x_coordinates g)).1

theorem xExponent_unique (g : G) (a : XExponent C)
    (ha : EqMod (gamma G 2) g (xWord C a)) :
    xExponent C g = a :=
  ((Classical.choose_spec (C.x_coordinates g)).2 a ha).symm

noncomputable def xRemainder (g : G) : gamma G 2 :=
  ⟨g * (xWord C (xExponent C g))⁻¹, xExponent_spec C g⟩

noncomputable def yExponent (g : gamma G 2) : YExponent C :=
  Classical.choose (C.y_coordinates g)

theorem yExponent_spec (g : gamma G 2) :
    EqMod (gamma G 3) (g : G) (yWord C (yExponent C g)) :=
  (Classical.choose_spec (C.y_coordinates g)).1

theorem yExponent_unique (g : gamma G 2) (a : YExponent C)
    (ha : EqMod (gamma G 3) (g : G) (yWord C a)) :
    yExponent C g = a :=
  ((Classical.choose_spec (C.y_coordinates g)).2 a ha).symm

noncomputable def yRemainder (g : gamma G 2) : gamma G 3 :=
  ⟨(g : G) * (yWord C (yExponent C g))⁻¹, yExponent_spec C g⟩

noncomputable def zExponent (g : gamma G 3) : ZExponent C :=
  Classical.choose (C.z_coordinates g)

theorem zExponent_spec (g : gamma G 3) :
    EqMod (gamma G 4) (g : G) (zWord C (zExponent C g)) :=
  (Classical.choose_spec (C.z_coordinates g)).1

theorem zExponent_unique (g : gamma G 3) (a : ZExponent C)
    (ha : EqMod (gamma G 4) (g : G) (zWord C a)) :
    zExponent C g = a :=
  ((Classical.choose_spec (C.z_coordinates g)).2 a ha).symm

noncomputable def zRemainder (g : gamma G 3) : gamma G 4 :=
  ⟨(g : G) * (zWord C (zExponent C g))⁻¹, zExponent_spec C g⟩

/-- Full bounded coordinates together with the exact fourth-layer remainder. -/
@[ext]
structure NormalCoordinates where
  xExp : XExponent C
  yExp : YExponent C
  zExp : ZExponent C
  central : gamma G 4

/-- Evaluation from deepest layer to shallowest. -/
def normalEval (n : NormalCoordinates C) : G :=
  (n.central : G) * zWord C n.zExp * yWord C n.yExp * xWord C n.xExp

noncomputable def normalCoordinates (g : G) : NormalCoordinates C where
  xExp := xExponent C g
  yExp := yExponent C (xRemainder C g)
  zExp := zExponent C (yRemainder C (xRemainder C g))
  central := zRemainder C (yRemainder C (xRemainder C g))

theorem normalEval_eqMod_x (n : NormalCoordinates C) :
    EqMod (gamma G 2) (normalEval C n) (xWord C n.xExp) := by
  have hcentral2 : (n.central : G) ∈ gamma G 2 :=
    gamma_antitone (G := G) (by omega : 2 ≤ 4) n.central.2
  have hz2 := zWord_mem_gamma2 C n.zExp
  have hy2 := yWord_mem_gamma2 C n.yExp
  have hp : (n.central : G) * zWord C n.zExp * yWord C n.yExp ∈ gamma G 2 :=
    (gamma G 2).mul_mem ((gamma G 2).mul_mem hcentral2 hz2) hy2
  simpa [EqMod, normalEval, mul_assoc] using hp

theorem xExponent_normalEval (n : NormalCoordinates C) :
    xExponent C (normalEval C n) = n.xExp :=
  xExponent_unique C (normalEval C n) n.xExp (normalEval_eqMod_x C n)

theorem xRemainder_normalEval (n : NormalCoordinates C) :
    (xRemainder C (normalEval C n) : G) =
      (n.central : G) * zWord C n.zExp * yWord C n.yExp := by
  change normalEval C n * (xWord C (xExponent C (normalEval C n)))⁻¹ = _
  rw [xExponent_normalEval]
  simp [normalEval, mul_assoc]

theorem xRemainder_normalEval_eqMod_y (n : NormalCoordinates C) :
    EqMod (gamma G 3) (xRemainder C (normalEval C n) : G) (yWord C n.yExp) := by
  have hcentral3 : (n.central : G) ∈ gamma G 3 :=
    gamma_antitone (G := G) (by omega : 3 ≤ 4) n.central.2
  have hz3 := zWord_mem_gamma3 C n.zExp
  have hp : (n.central : G) * zWord C n.zExp ∈ gamma G 3 :=
    (gamma G 3).mul_mem hcentral3 hz3
  rw [xRemainder_normalEval]
  simpa [EqMod, mul_assoc] using hp

theorem yExponent_xRemainder_normalEval (n : NormalCoordinates C) :
    yExponent C (xRemainder C (normalEval C n)) = n.yExp :=
  yExponent_unique C _ n.yExp (xRemainder_normalEval_eqMod_y C n)

theorem yRemainder_xRemainder_normalEval (n : NormalCoordinates C) :
    (yRemainder C (xRemainder C (normalEval C n)) : G) =
      (n.central : G) * zWord C n.zExp := by
  change (xRemainder C (normalEval C n) : G) *
      (yWord C (yExponent C (xRemainder C (normalEval C n))))⁻¹ = _
  rw [yExponent_xRemainder_normalEval, xRemainder_normalEval]
  simp [mul_assoc]

theorem yRemainder_xRemainder_normalEval_eqMod_z (n : NormalCoordinates C) :
    EqMod (gamma G 4) (yRemainder C (xRemainder C (normalEval C n)) : G)
      (zWord C n.zExp) := by
  rw [yRemainder_xRemainder_normalEval]
  simp [EqMod, mul_assoc, n.central.2]

theorem zExponent_yRemainder_xRemainder_normalEval (n : NormalCoordinates C) :
    zExponent C (yRemainder C (xRemainder C (normalEval C n))) = n.zExp :=
  zExponent_unique C _ n.zExp (yRemainder_xRemainder_normalEval_eqMod_z C n)

theorem zRemainder_yRemainder_xRemainder_normalEval (n : NormalCoordinates C) :
    zRemainder C (yRemainder C (xRemainder C (normalEval C n))) = n.central := by
  apply Subtype.ext
  change (yRemainder C (xRemainder C (normalEval C n)) : G) *
      (zWord C (zExponent C (yRemainder C (xRemainder C (normalEval C n)))))⁻¹ =
        (n.central : G)
  rw [zExponent_yRemainder_xRemainder_normalEval,
    yRemainder_xRemainder_normalEval]
  simp [mul_assoc]

theorem normalEval_normalCoordinates (g : G) :
    normalEval C (normalCoordinates C g) = g := by
  simp only [normalEval, normalCoordinates, zRemainder, yRemainder, xRemainder]
  group

theorem normalCoordinates_normalEval (n : NormalCoordinates C) :
    normalCoordinates C (normalEval C n) = n := by
  apply NormalCoordinates.ext
  · exact xExponent_normalEval C n
  · exact yExponent_xRemainder_normalEval C n
  · exact zExponent_yRemainder_xRemainder_normalEval C n
  · exact zRemainder_yRemainder_xRemainder_normalEval C n

/-- D1: bounded layer coordinates and the exact `γ₄` tail form a genuine
set-theoretic normal-form equivalence with the group. -/
noncomputable def normalFormEquiv : NormalCoordinates C ≃ G where
  toFun := normalEval C
  invFun := normalCoordinates C
  left_inv := normalCoordinates_normalEval C
  right_inv := normalEval_normalCoordinates C

/-! ## Forward normal form

The preceding equivalence uses the order `gamma4 * Z * Y * X`, which makes
successive right cancellation literal.  The augmentation-basis argument uses
the opposite, weight-increasing order `X * Y * Z * gamma4`.  Normality of the
lower-central terms lets us remove each chosen word on the left and derive
that second normal form from exactly the same coordinate hypotheses.
-/

theorem leftRemainder_mem {H : Subgroup G} (hH : H.Normal) {g w : G}
    (h : EqMod H g w) : w⁻¹ * g ∈ H := by
  have hc := hH.conj_mem' (g * w⁻¹) h w
  simpa [mul_assoc] using hc

noncomputable def xForwardRemainder (g : G) : gamma G 2 :=
  ⟨(xWord C (xExponent C g))⁻¹ * g,
    leftRemainder_mem (gamma_normal (G := G) 2) (xExponent_spec C g)⟩

noncomputable def yForwardRemainder (g : gamma G 2) : gamma G 3 :=
  ⟨(yWord C (yExponent C g))⁻¹ * (g : G),
    leftRemainder_mem (gamma_normal (G := G) 3) (yExponent_spec C g)⟩

noncomputable def zForwardRemainder (g : gamma G 3) : gamma G 4 :=
  ⟨(zWord C (zExponent C g))⁻¹ * (g : G),
    leftRemainder_mem (gamma_normal (G := G) 4) (zExponent_spec C g)⟩

/-- Evaluation in the weight-increasing order used by basic products. -/
def forwardNormalEval (n : NormalCoordinates C) : G :=
  xWord C n.xExp * yWord C n.yExp * zWord C n.zExp * (n.central : G)

noncomputable def forwardNormalCoordinates (g : G) : NormalCoordinates C where
  xExp := xExponent C g
  yExp := yExponent C (xForwardRemainder C g)
  zExp := zExponent C (yForwardRemainder C (xForwardRemainder C g))
  central := zForwardRemainder C (yForwardRemainder C (xForwardRemainder C g))

theorem forwardNormalEval_forwardNormalCoordinates (g : G) :
    forwardNormalEval C (forwardNormalCoordinates C g) = g := by
  simp only [forwardNormalEval, forwardNormalCoordinates, zForwardRemainder,
    yForwardRemainder, xForwardRemainder]
  group

theorem forwardNormalEval_eqMod_x (n : NormalCoordinates C) :
    EqMod (gamma G 2) (forwardNormalEval C n) (xWord C n.xExp) := by
  have hcentral2 : (n.central : G) ∈ gamma G 2 :=
    gamma_antitone (G := G) (by omega : 2 ≤ 4) n.central.2
  have hz2 := zWord_mem_gamma2 C n.zExp
  have hy2 := yWord_mem_gamma2 C n.yExp
  have htail : yWord C n.yExp * zWord C n.zExp * (n.central : G) ∈ gamma G 2 :=
    (gamma G 2).mul_mem ((gamma G 2).mul_mem hy2 hz2) hcentral2
  simpa [EqMod, forwardNormalEval, mul_assoc] using
    (gamma_normal (G := G) 2).conj_mem
      (yWord C n.yExp * zWord C n.zExp * (n.central : G)) htail (xWord C n.xExp)

theorem xExponent_forwardNormalEval (n : NormalCoordinates C) :
    xExponent C (forwardNormalEval C n) = n.xExp :=
  xExponent_unique C _ n.xExp (forwardNormalEval_eqMod_x C n)

theorem xForwardRemainder_forwardNormalEval (n : NormalCoordinates C) :
    (xForwardRemainder C (forwardNormalEval C n) : G) =
      yWord C n.yExp * zWord C n.zExp * (n.central : G) := by
  change (xWord C (xExponent C (forwardNormalEval C n)))⁻¹ *
      forwardNormalEval C n = _
  rw [xExponent_forwardNormalEval]
  simp [forwardNormalEval, mul_assoc]

theorem xForwardRemainder_forwardNormalEval_eqMod_y (n : NormalCoordinates C) :
    EqMod (gamma G 3) (xForwardRemainder C (forwardNormalEval C n) : G)
      (yWord C n.yExp) := by
  have hcentral3 : (n.central : G) ∈ gamma G 3 :=
    gamma_antitone (G := G) (by omega : 3 ≤ 4) n.central.2
  have hz3 := zWord_mem_gamma3 C n.zExp
  have htail : zWord C n.zExp * (n.central : G) ∈ gamma G 3 :=
    (gamma G 3).mul_mem hz3 hcentral3
  rw [xForwardRemainder_forwardNormalEval]
  simpa [EqMod, mul_assoc] using
    (gamma_normal (G := G) 3).conj_mem
      (zWord C n.zExp * (n.central : G)) htail (yWord C n.yExp)

theorem yExponent_xForwardRemainder_forwardNormalEval (n : NormalCoordinates C) :
    yExponent C (xForwardRemainder C (forwardNormalEval C n)) = n.yExp :=
  yExponent_unique C _ n.yExp (xForwardRemainder_forwardNormalEval_eqMod_y C n)

theorem yForwardRemainder_xForwardRemainder_forwardNormalEval
    (n : NormalCoordinates C) :
    (yForwardRemainder C (xForwardRemainder C (forwardNormalEval C n)) : G) =
      zWord C n.zExp * (n.central : G) := by
  change (yWord C (yExponent C (xForwardRemainder C (forwardNormalEval C n))))⁻¹ *
      (xForwardRemainder C (forwardNormalEval C n) : G) = _
  rw [yExponent_xForwardRemainder_forwardNormalEval,
    xForwardRemainder_forwardNormalEval]
  simp [mul_assoc]

theorem yForwardRemainder_xForwardRemainder_forwardNormalEval_eqMod_z
    (n : NormalCoordinates C) :
    EqMod (gamma G 4)
      (yForwardRemainder C (xForwardRemainder C (forwardNormalEval C n)) : G)
      (zWord C n.zExp) := by
  rw [yForwardRemainder_xForwardRemainder_forwardNormalEval]
  exact (gamma_normal (G := G) 4).conj_mem (n.central : G) n.central.2
    (zWord C n.zExp)

theorem zExponent_yForwardRemainder_xForwardRemainder_forwardNormalEval
    (n : NormalCoordinates C) :
    zExponent C
      (yForwardRemainder C (xForwardRemainder C (forwardNormalEval C n))) = n.zExp :=
  zExponent_unique C _ n.zExp
    (yForwardRemainder_xForwardRemainder_forwardNormalEval_eqMod_z C n)

theorem zForwardRemainder_yForwardRemainder_xForwardRemainder_forwardNormalEval
    (n : NormalCoordinates C) :
    zForwardRemainder C
      (yForwardRemainder C (xForwardRemainder C (forwardNormalEval C n))) = n.central := by
  apply Subtype.ext
  change (zWord C (zExponent C
      (yForwardRemainder C (xForwardRemainder C (forwardNormalEval C n)))))⁻¹ *
      (yForwardRemainder C (xForwardRemainder C (forwardNormalEval C n)) : G) =
        (n.central : G)
  rw [zExponent_yForwardRemainder_xForwardRemainder_forwardNormalEval,
    yForwardRemainder_xForwardRemainder_forwardNormalEval]
  simp

theorem forwardNormalCoordinates_forwardNormalEval (n : NormalCoordinates C) :
    forwardNormalCoordinates C (forwardNormalEval C n) = n := by
  apply NormalCoordinates.ext
  · exact xExponent_forwardNormalEval C n
  · exact yExponent_xForwardRemainder_forwardNormalEval C n
  · exact zExponent_yForwardRemainder_xForwardRemainder_forwardNormalEval C n
  · exact
      zForwardRemainder_yForwardRemainder_xForwardRemainder_forwardNormalEval C n

/-- D1 in the order used in the manuscript: `X * Y * Z * gamma4`. -/
noncomputable def forwardNormalFormEquiv : NormalCoordinates C ≃ G where
  toFun := forwardNormalEval C
  invFun := forwardNormalCoordinates C
  left_inv := forwardNormalCoordinates_forwardNormalEval C
  right_inv := forwardNormalEval_forwardNormalCoordinates C

/-! ## Exact fourth-layer remainders for the structural equations -/

def xStructureWord (i : Fin C.s) : G :=
  orderedProduct (fun k => C.y k ^ C.b i k) *
    orderedProduct (fun l => C.z l ^ C.c i l)

def yStructureWord (k : Fin C.t) : G :=
  orderedProduct fun l => C.z l ^ C.deltaCoeff k l

def commStructureWord (p : StrictPair C.s) : G :=
  orderedProduct fun l => C.z l ^ C.alpha p.i p.j l

/-- Exact `γ₄` remainder in the normal form of `xᵢ ^ dᵢ`. -/
def xPowerRemainder (i : Fin C.s) : gamma G 4 :=
  ⟨C.x i ^ C.d i * (xStructureWord C i)⁻¹, C.structure_x i⟩

/-- Exact `γ₄` remainder in the normal form of `yₖ ^ eₖ`. -/
def yPowerRemainder (k : Fin C.t) : gamma G 4 :=
  ⟨C.y k ^ C.e k * (yStructureWord C k)⁻¹, C.structure_y k⟩

/-- Exact `γ₄` remainder in the normal form of the structural commutator. -/
def commPowerRemainder (p : StrictPair C.s) : gamma G 4 :=
  ⟨commR (C.x p.i ^ C.d p.i) (C.x p.j) * (commStructureWord C p)⁻¹,
    C.structure_comm p⟩

/-- The cyclic power of a weight-three lift, regarded in `γ₄`. -/
def zPowerRemainder (l : Fin C.r) : gamma G 4 :=
  ⟨C.z l ^ C.f l, C.z_power_mem l⟩

theorem x_power_eq_remainder_mul_structure (i : Fin C.s) :
    C.x i ^ C.d i = (xPowerRemainder C i : G) * xStructureWord C i := by
  simp only [xPowerRemainder]
  group

theorem y_power_eq_remainder_mul_structure (k : Fin C.t) :
    C.y k ^ C.e k = (yPowerRemainder C k : G) * yStructureWord C k := by
  simp only [yPowerRemainder]
  group

theorem comm_power_eq_remainder_mul_structure (p : StrictPair C.s) :
    commR (C.x p.i ^ C.d p.i) (C.x p.j) =
      (commPowerRemainder C p : G) * commStructureWord C p := by
  simp only [commPowerRemainder]
  group

/-- Under the class-four hypothesis the exact fourth-layer remainder may be
moved to the conventional rightmost position. -/
theorem x_power_eq_structure_mul_remainder (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) :
    C.x i ^ C.d i = xStructureWord C i * (xPowerRemainder C i : G) := by
  rw [x_power_eq_remainder_mul_structure]
  exact (gamma4_commutes hclass (xPowerRemainder C i).2 (xStructureWord C i)).eq

theorem y_power_eq_structure_mul_remainder (hclass : gamma G 5 = ⊥)
    (k : Fin C.t) :
    C.y k ^ C.e k = yStructureWord C k * (yPowerRemainder C k : G) := by
  rw [y_power_eq_remainder_mul_structure]
  exact (gamma4_commutes hclass (yPowerRemainder C k).2 (yStructureWord C k)).eq

theorem comm_power_eq_structure_mul_remainder (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    commR (C.x p.i ^ C.d p.i) (C.x p.j) =
      commStructureWord C p * (commPowerRemainder C p : G) := by
  rw [comm_power_eq_remainder_mul_structure]
  exact (gamma4_commutes hclass (commPowerRemainder C p).2
    (commStructureWord C p)).eq

end CyclicCoordinates

end Tahara
