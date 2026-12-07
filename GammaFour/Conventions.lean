import Tahara.GroupCalculus

namespace GammaFour

abbrev paperComm {G : Type*} [Group G] (a b : G) : G := Tahara.commR a b
abbrev conjugateBy {G : Type*} [Group G] (a b : G) : G := Tahara.conjR a b
abbrev gamma (G : Type*) [Group G] (n : ℕ) : Subgroup G := Tahara.gamma G n
abbrev orderedProduct := @Tahara.orderedProduct

variable {G : Type*} [Group G]

theorem paperComm_swap (a b : G) : paperComm b a = (paperComm a b)⁻¹ := by
  simp [paperComm, Tahara.commR, mul_inv_rev, mul_assoc]

theorem map_paperComm {H : Type*} [Group H] (f : G →* H) (a b : G) :
    f (paperComm a b) = paperComm (f a) (f b) := by
  simp [paperComm, Tahara.commR]

def leftComm (a : G) : List G → G
  | [] => a
  | b :: bs => leftComm (paperComm a b) bs

theorem map_leftComm {H : Type*} [Group H] (f : G →* H) (a : G) (bs : List G) :
    f (leftComm a bs) = leftComm (f a) (bs.map f) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [leftComm, List.map_cons, ih, map_paperComm]

end GammaFour
