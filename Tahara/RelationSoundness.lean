import Tahara.PhiMap

/-!
# Soundness of Tahara's seven relation families

Each relation is evaluated by `Phi` and its error is proved to belong to
`I⁵`.  The proofs in this file use only exact group-ring identities and the
augmentation-power calculus; presentation completeness is not used.
-/

namespace Tahara

variable {G : Type*} [Group G]

/-! First-order expansion lemmas, used repeatedly below. -/

theorem delta_pow_sub_nat_smul_mem_AugPow_twice
    {w : ℕ} (hw : 1 ≤ w) {g : G} (hg : delta G g ∈ AugPow G w) :
    ∀ n : ℕ,
      delta G (g ^ n) - (n : ℤ) • delta G g ∈ AugPow G (2 * w) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hpow : delta G (g ^ n) ∈ AugPow G w := by
        change g ^ n ∈ dimensionSubgroup G w hw
        exact (dimensionSubgroup G w hw).pow_mem hg n
      have hprod : delta G (g ^ n) * delta G g ∈ AugPow G (w + w) :=
        mul_mem_AugPow_all G hpow hg
      have hprod' : delta G (g ^ n) * delta G g ∈ AugPow G (2 * w) := by
        simpa [two_mul] using hprod
      have hadd := Submodule.add_mem (AugPow G (2 * w)) ih hprod'
      rw [pow_succ, delta_mul]
      have heq :
          (delta G (g ^ n) + delta G g + delta G (g ^ n) * delta G g) -
              ((n + 1 : ℕ) : ℤ) • delta G g =
            (delta G (g ^ n) - (n : ℤ) • delta G g) +
              delta G (g ^ n) * delta G g := by
        push_cast
        rw [add_smul, one_smul]
        abel
      rw [heq]
      exact hadd

theorem delta_zpow_sub_zsmul_mem_AugPow_twice_of_nonneg
    {w : ℕ} (hw : 1 ≤ w) {g : G} (hg : delta G g ∈ AugPow G w)
    (n : ℤ) (hn : 0 ≤ n) :
    delta G (g ^ n) - n • delta G g ∈ AugPow G (2 * w) := by
  have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  have h := delta_pow_sub_nat_smul_mem_AugPow_twice (G := G) hw hg n.toNat
  rw [← hncast, zpow_natCast]
  exact h

theorem delta_list_prod_sub_sum_mem_AugPow_twice
    {w : ℕ} (hw : 1 ≤ w) :
    ∀ (word : List G),
      (∀ g ∈ word, delta G g ∈ AugPow G w) →
      delta G word.prod - (word.map (delta G)).sum ∈ AugPow G (2 * w) := by
  intro word hword
  induction word with
  | nil => simp
  | cons head tail ih =>
      have hhead : delta G head ∈ AugPow G w := hword head (by simp)
      have htailEach : ∀ g ∈ tail, delta G g ∈ AugPow G w := by
        intro g hg
        exact hword g (by simp [hg])
      have hi := ih htailEach
      have htail : delta G tail.prod ∈ AugPow G w := by
        change tail.prod ∈ dimensionSubgroup G w hw
        apply (dimensionSubgroup G w hw).list_prod_mem
        intro g hg
        exact htailEach g hg
      have hprod : delta G head * delta G tail.prod ∈ AugPow G (w + w) :=
        mul_mem_AugPow_all G hhead htail
      have hprod' : delta G head * delta G tail.prod ∈ AugPow G (2 * w) := by
        simpa [two_mul] using hprod
      have hadd := Submodule.add_mem (AugPow G (2 * w)) hi hprod'
      simp only [List.prod_cons, List.map_cons, List.sum_cons]
      rw [delta_mul]
      have heq :
          (delta G head + delta G tail.prod + delta G head * delta G tail.prod) -
              (delta G head + (tail.map (delta G)).sum) =
            (delta G tail.prod - (tail.map (delta G)).sum) +
              delta G head * delta G tail.prod := by
        abel
      rw [heq]
      exact hadd

theorem delta_orderedProduct_zpow_sub_sum_mem_AugPow_twice_of_nonneg
    {I : Type*} [Fintype I] [LinearOrder I]
    {w : ℕ} (hw : 1 ≤ w) (g : I → G) (a : I → ℤ)
    (hg : ∀ i, delta G (g i) ∈ AugPow G w) (ha : ∀ i, 0 ≤ a i) :
    delta G (orderedProduct fun i => g i ^ a i) -
        ∑ i, a i • delta G (g i) ∈ AugPow G (2 * w) := by
  classical
  let indices : List I := Finset.univ.sort (· ≤ ·)
  let word : List G := indices.map fun i => g i ^ a i
  have hpowMem : ∀ i, delta G (g i ^ a i) ∈ AugPow G w := by
    intro i
    change g i ^ a i ∈ dimensionSubgroup G w hw
    exact (dimensionSubgroup G w hw).zpow_mem (hg i) (a i)
  have hword : ∀ x ∈ word, delta G x ∈ AugPow G w := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _hi, rfl⟩
    exact hpowMem i
  have hprod := delta_list_prod_sub_sum_mem_AugPow_twice (G := G) hw word hword
  have hpowers :
      (word.map (delta G)).sum = ∑ i, delta G (g i ^ a i) := by
    dsimp only [word, indices]
    rw [List.map_map]
    have hp := (Finset.sort_perm_toList (· ≤ ·) (Finset.univ : Finset I)).map
      (fun i => delta G (g i ^ a i))
    exact hp.sum_eq.trans (by simp)
  have hlinear :
      ∑ i, (delta G (g i ^ a i) - a i • delta G (g i)) ∈
        AugPow G (2 * w) := by
    apply Submodule.sum_mem
    intro i _
    exact delta_zpow_sub_zsmul_mem_AugPow_twice_of_nonneg
      (G := G) hw (hg i) (a i) (ha i)
  have heq :
      delta G word.prod - ∑ i, a i • delta G (g i) =
        (delta G word.prod - (word.map (delta G)).sum) +
          ∑ i, (delta G (g i ^ a i) - a i • delta G (g i)) := by
    rw [hpowers, Finset.sum_sub_distrib]
    abel
  change delta G word.prod - ∑ i, a i • delta G (g i) ∈ AugPow G (2 * w)
  rw [heq]
  exact Submodule.add_mem _ hprod hlinear

/-- The exact interchange formula with its two displayed leading terms
removed.  Callers provide the three weight estimates for the remaining
terms. -/
theorem delta_interchange_error_mem_AugPow
    (n : ℕ) (a b : G)
    (h₁ : delta G a * delta G (commR a b) ∈ AugPow G n)
    (h₂ : delta G b * delta G (commR a b) ∈ AugPow G n)
    (h₃ : delta G b * delta G a * delta G (commR a b) ∈ AugPow G n) :
    delta G a * delta G b -
      (delta G b * delta G a + delta G (commR a b)) ∈ AugPow G n := by
  rw [delta_interchange]
  have heq :
      (delta G b * delta G a + delta G (commR a b) +
            delta G a * delta G (commR a b) +
          delta G b * delta G (commR a b) +
        delta G b * delta G a * delta G (commR a b)) -
          (delta G b * delta G a + delta G (commR a b)) =
        delta G a * delta G (commR a b) +
          delta G b * delta G (commR a b) +
            delta G b * delta G a * delta G (commR a b) := by
    abel
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _ h₁ h₂) h₃

namespace CyclicCoordinates

variable (C : CyclicCoordinates G) (D : GammaFourCoordinates G)

/-- Equality criterion for two explicitly represented classes in `I³/I⁵`. -/
theorem quotient35Of_eq_of_sub_mem
    {z w : ZG G} (hz : z ∈ AugPow G 3) (hw : w ∈ AugPow G 3)
    (h5 : z - w ∈ AugPow G 5) :
    quotient35Of (G := G) z hz = quotient35Of (G := G) w hw := by
  change (I5InI3 G).mkQ ⟨z, hz⟩ = (I5InI3 G).mkQ ⟨w, hw⟩
  rw [I5InI3_mkQ_eq_iff]
  exact h5

/-- The explicit representative constructor respects addition.  These four
small lemmas are deliberately kept at the `ZG` level: they let the longer
relation calculations be normalized without exposing the proof fields of
`AugPow G 3`. -/
theorem quotient35Of_add
    {z w : ZG G} (hz : z ∈ AugPow G 3) (hw : w ∈ AugPow G 3) :
    quotient35Of (G := G) z hz + quotient35Of (G := G) w hw =
      quotient35Of (G := G) (z + w) (Submodule.add_mem _ hz hw) := by
  unfold quotient35Of
  rw [← LinearMap.map_add]
  congr 1

theorem quotient35Of_sub
    {z w : ZG G} (hz : z ∈ AugPow G 3) (hw : w ∈ AugPow G 3) :
    quotient35Of (G := G) z hz - quotient35Of (G := G) w hw =
      quotient35Of (G := G) (z - w) (Submodule.sub_mem _ hz hw) := by
  unfold quotient35Of
  rw [← LinearMap.map_sub]
  congr 1

theorem quotient35Of_zsmul
    (a : ℤ) {z : ZG G} (hz : z ∈ AugPow G 3) :
    a • quotient35Of (G := G) z hz =
      quotient35Of (G := G) (a • z) (Submodule.smul_mem _ a hz) := by
  unfold quotient35Of
  rw [← LinearMap.map_smul]
  congr 1

theorem quotient35Of_sum
    {I : Type*} [Fintype I] (z : I → ZG G)
    (hz : ∀ i, z i ∈ AugPow G 3) :
    (∑ i, quotient35Of (G := G) (z i) (hz i)) =
      quotient35Of (G := G) (∑ i, z i)
        (Submodule.sum_mem _ fun i _ => hz i) := by
  unfold quotient35Of
  rw [← map_sum]
  apply congrArg (I5InI3 G).mkQ
  apply Subtype.ext
  simp

/-- G9: the first relation family is killed by `Phi`. -/
theorem Phi_relation_I (l : Fin C.r) :
    Phi C D (relationI C D l) = 0 := by
  rw [relationI, map_sub, map_zsmul, Phi_freeZUnit, Phi_centralElement]
  apply sub_eq_zero.mpr
  rw [centralImageHom_apply]
  change (C.f l : ℤ) •
      quotient35Of (G := G) (delta G (C.z l)) _ =
    quotient35Of (G := G) (delta G (C.z l ^ C.f l)) _
  change (C.f l : ℤ) • (I5InI3 G).mkQ ⟨delta G (C.z l), _⟩ =
    (I5InI3 G).mkQ ⟨delta G (C.z l ^ C.f l), _⟩
  rw [← LinearMap.map_smul]
  rw [I5InI3_mkQ_eq_iff]
  change (C.f l : ℤ) • delta G (C.z l) -
      delta G (C.z l ^ C.f l) ∈ AugPow G 5
  have hz : delta G (C.z l) ∈ AugPow G 3 :=
    delta_gamma_mem 3 (C.z_mem l)
  have hpow : delta G (C.z l) ^ C.f l ∈ AugPow G (3 * C.f l) :=
    pow_mem_AugPow G hz (C.f l)
  have hpow5 : delta G (C.z l) ^ C.f l ∈ AugPow G 5 :=
    AugPow_antitone_of_pos G (by omega) (by
      have hf := C.f_ge_two l
      omega) hpow
  have hhigher6 : higherBinomial (delta G (C.z l)) (C.f l) ∈ AugPow G 6 :=
    higherBinomial_mem_AugPow_twice (G := G) (by omega) hz (C.f l)
  have hhigher5 : higherBinomial (delta G (C.z l)) (C.f l) ∈ AugPow G 5 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hhigher6
  rw [linear_delta_eq_power_delta_sub (G := G) (g := C.z l)
    (C.f_ge_two l)]
  have heq :
      (delta G (C.z l ^ C.f l) - delta G (C.z l) ^ C.f l -
          higherBinomial (delta G (C.z l)) (C.f l)) -
          delta G (C.z l ^ C.f l) =
        -(delta G (C.z l) ^ C.f l) -
          higherBinomial (delta G (C.z l)) (C.f l) := by
    abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.neg_mem _ hpow5) hhigher5

theorem delta_yStructureWord_sub_linear_mem_six (k : Fin C.t) :
    delta G (yStructureWord C k) -
        ∑ l, C.deltaCoeff k l • delta G (C.z l) ∈ AugPow G 6 := by
  unfold yStructureWord
  simpa using
    (delta_orderedProduct_zpow_sub_sum_mem_AugPow_twice_of_nonneg
      (G := G) (w := 3) (by omega) (fun l => C.z l)
      (fun l => C.deltaCoeff k l)
      (fun l => delta_gamma_mem 3 (C.z_mem l))
      (fun l => C.delta_nonneg k l))

/-- The part of the full binomial expansion after its linear and quadratic
terms has augmentation degree at least three.  The cancellation at order two
is kept explicit, which is essential when the cyclic order is exactly two. -/
theorem cubicBinomialTail_mem_AugPow_three
    {B : ZG G} (hB : B ∈ AugPow G 1) (m : ℕ) (hm : 2 ≤ m) :
    B ^ m + higherBinomial B m - binomZ m 2 • B ^ 2 ∈ AugPow G 3 := by
  by_cases hm2 : m = 2
  · subst m
    simp [higherBinomial, binomZ]
  · have hm3 : 3 ≤ m := by omega
    have hBm : B ^ m ∈ AugPow G m := by
      simpa using pow_mem_AugPow G hB m
    have hBm3 : B ^ m ∈ AugPow G 3 :=
      AugPow_antitone_of_pos G (by omega) hm3 hBm
    have hsplit : m - 2 = (m - 3) + 1 := by omega
    have htail :
        ∑ k ∈ Finset.range (m - 3),
            ((m.choose (k + 3) : ℕ) : ℤ) • B ^ (k + 3) ∈ AugPow G 3 := by
      apply Submodule.sum_mem
      intro k hk
      apply Submodule.smul_mem
      have hp := pow_mem_AugPow G hB (k + 3)
      exact AugPow_antitone_of_pos G (by omega) (by omega) hp
    unfold higherBinomial
    rw [hsplit, Finset.sum_range_succ']
    simp only [Nat.zero_add, binomZ]
    have hshift :
        ∑ k ∈ Finset.range (m - 3),
            ((m.choose (k + 1 + 2) : ℕ) : ℤ) • B ^ (k + 1 + 2) =
          ∑ k ∈ Finset.range (m - 3),
            ((m.choose (k + 3) : ℕ) : ℤ) • B ^ (k + 3) := by
      apply Finset.sum_congr rfl
      intro k _
      simp [Nat.add_assoc]
    rw [hshift]
    have heq :
        B ^ m +
              ((∑ k ∈ Finset.range (m - 3),
                  ((m.choose (k + 3) : ℕ) : ℤ) • B ^ (k + 3)) +
                ((m.choose 2 : ℕ) : ℤ) • B ^ 2) -
            ((m.choose 2 : ℕ) : ℤ) • B ^ 2 =
          B ^ m + ∑ k ∈ Finset.range (m - 3),
            ((m.choose (k + 3) : ℕ) : ℤ) • B ^ (k + 3) := by
      abel
    rw [heq]
    exact Submodule.add_mem _ hBm3 htail

theorem quarticBinomialTail_mem_AugPow_four
    {B : ZG G} (hB : B ∈ AugPow G 1) (m : ℕ) (hm : 2 ≤ m) :
    B ^ m + higherBinomial B m - binomZ m 2 • B ^ 2 -
      binomZ m 3 • B ^ 3 ∈ AugPow G 4 := by
  by_cases hm2 : m = 2
  · subst m
    simp [higherBinomial, binomZ]
  by_cases hm3 : m = 3
  · subst m
    simp [higherBinomial, binomZ]
  have hm4 : 4 ≤ m := by omega
  have hBm : B ^ m ∈ AugPow G m := by
    simpa using pow_mem_AugPow G hB m
  have hBm4 : B ^ m ∈ AugPow G 4 :=
    AugPow_antitone_of_pos G (by omega) hm4 hBm
  have htail :
      ∑ k ∈ Finset.range (m - 4),
          ((m.choose (k + 4) : ℕ) : ℤ) • B ^ (k + 4) ∈ AugPow G 4 := by
    apply Submodule.sum_mem
    intro k hk
    apply Submodule.smul_mem
    have hp := pow_mem_AugPow G hB (k + 4)
    exact AugPow_antitone_of_pos G (by omega) (by omega) hp
  have hsplit : m - 2 = ((m - 4) + 1) + 1 := by omega
  unfold higherBinomial
  rw [hsplit, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_add, binomZ]
  have hshift :
      ∑ k ∈ Finset.range (m - 4),
          ((m.choose (k + 1 + 1 + 2) : ℕ) : ℤ) • B ^ (k + 1 + 1 + 2) =
        ∑ k ∈ Finset.range (m - 4),
          ((m.choose (k + 4) : ℕ) : ℤ) • B ^ (k + 4) := by
    apply Finset.sum_congr rfl
    intro k _
    simp [Nat.add_assoc]
  rw [hshift]
  have heq :
      B ^ m +
            (((∑ k ∈ Finset.range (m - 4),
                ((m.choose (k + 4) : ℕ) : ℤ) • B ^ (k + 4)) +
              ((m.choose 3 : ℕ) : ℤ) • B ^ 3) +
              ((m.choose 2 : ℕ) : ℤ) • B ^ 2) -
          ((m.choose 2 : ℕ) : ℤ) • B ^ 2 -
        ((m.choose 3 : ℕ) : ℤ) • B ^ 3 =
      B ^ m + ∑ k ∈ Finset.range (m - 4),
        ((m.choose (k + 4) : ℕ) : ℤ) • B ^ (k + 4) := by
    abel
  rw [heq]
  exact Submodule.add_mem _ hBm4 htail

theorem xPowerCubicTruncation_error_mem_four (i : Fin C.s) :
    (C.d i : ℤ) • delta G (C.x i) +
        binomZ (C.d i) 2 • delta G (C.x i) ^ 2 +
        binomZ (C.d i) 3 • delta G (C.x i) ^ 3 -
      delta G (C.x i ^ C.d i) ∈ AugPow G 4 := by
  let X := delta G (C.x i)
  have hX : X ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have htail4 := quarticBinomialTail_mem_AugPow_four (G := G)
    hX (C.d i) (C.d_ge_two i)
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.x i) (C.d_ge_two i)
  change (C.d i : ℤ) • X + binomZ (C.d i) 2 • X ^ 2 +
      binomZ (C.d i) 3 • X ^ 3 - delta G (C.x i ^ C.d i) ∈ AugPow G 4
  rw [hlinear]
  have heq :
      (delta G (C.x i ^ C.d i) - X ^ C.d i - higherBinomial X (C.d i)) +
            binomZ (C.d i) 2 • X ^ 2 + binomZ (C.d i) 3 • X ^ 3 -
          delta G (C.x i ^ C.d i) =
        -(X ^ C.d i + higherBinomial X (C.d i) -
          binomZ (C.d i) 2 • X ^ 2 - binomZ (C.d i) 3 • X ^ 3) := by
    abel
  rw [heq]
  exact Submodule.neg_mem _ htail4

theorem delta_xStructureWord_sub_yLinear_mem_three (i : Fin C.s) :
    delta G (xStructureWord C i) -
        ∑ k, C.b i k • delta G (C.y k) ∈ AugPow G 3 := by
  let Yword := orderedProduct fun k => C.y k ^ C.b i k
  let Zword := orderedProduct fun l => C.z l ^ C.c i l
  let Ysum := ∑ k, C.b i k • delta G (C.y k)
  have hyLinear4 : delta G Yword - Ysum ∈ AugPow G 4 := by
    dsimp only [Yword, Ysum]
    simpa using
      (delta_orderedProduct_zpow_sub_sum_mem_AugPow_twice_of_nonneg
        (G := G) (w := 2) (by omega) (fun k => C.y k) (fun k => C.b i k)
        (fun k => delta_gamma_mem 2 (C.y_mem k)) (fun k => C.b_nonneg i k))
  have hyLinear3 : delta G Yword - Ysum ∈ AugPow G 3 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hyLinear4
  have hy : delta G Yword ∈ AugPow G 2 := by
    apply delta_gamma_mem 2
    apply orderedProduct_mem
    intro k
    exact (gamma G 2).zpow_mem (C.y_mem k) (C.b i k)
  have hz : delta G Zword ∈ AugPow G 3 := by
    apply delta_gamma_mem 3
    apply orderedProduct_mem
    intro l
    exact (gamma G 3).zpow_mem (C.z_mem l) (C.c i l)
  have hcross5 : delta G Yword * delta G Zword ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hy hz
  have hcross3 : delta G Yword * delta G Zword ∈ AugPow G 3 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hcross5
  change delta G (Yword * Zword) - Ysum ∈ AugPow G 3
  rw [delta_mul]
  have heq :
      (delta G Yword + delta G Zword + delta G Yword * delta G Zword) - Ysum =
        (delta G Yword - Ysum) + delta G Zword +
          delta G Yword * delta G Zword := by
    abel
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _ hyLinear3 hz) hcross3

theorem delta_xStructureWord_sub_yzLinear_mem_four (i : Fin C.s) :
    delta G (xStructureWord C i) -
        ((∑ k, C.b i k • delta G (C.y k)) +
          ∑ l, C.c i l • delta G (C.z l)) ∈ AugPow G 4 := by
  let Yword := orderedProduct fun k => C.y k ^ C.b i k
  let Zword := orderedProduct fun l => C.z l ^ C.c i l
  let Ysum := ∑ k, C.b i k • delta G (C.y k)
  let Zsum := ∑ l, C.c i l • delta G (C.z l)
  have hyLinear4 : delta G Yword - Ysum ∈ AugPow G 4 := by
    dsimp only [Yword, Ysum]
    simpa using
      (delta_orderedProduct_zpow_sub_sum_mem_AugPow_twice_of_nonneg
        (G := G) (w := 2) (by omega) (fun k => C.y k) (fun k => C.b i k)
        (fun k => delta_gamma_mem 2 (C.y_mem k)) (fun k => C.b_nonneg i k))
  have hzLinear6 : delta G Zword - Zsum ∈ AugPow G 6 := by
    dsimp only [Zword, Zsum]
    simpa using
      (delta_orderedProduct_zpow_sub_sum_mem_AugPow_twice_of_nonneg
        (G := G) (w := 3) (by omega) (fun l => C.z l) (fun l => C.c i l)
        (fun l => delta_gamma_mem 3 (C.z_mem l)) (fun l => C.c_nonneg i l))
  have hzLinear4 : delta G Zword - Zsum ∈ AugPow G 4 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hzLinear6
  have hy : delta G Yword ∈ AugPow G 2 := by
    apply delta_gamma_mem 2
    apply orderedProduct_mem
    intro k
    exact (gamma G 2).zpow_mem (C.y_mem k) (C.b i k)
  have hz : delta G Zword ∈ AugPow G 3 := by
    apply delta_gamma_mem 3
    apply orderedProduct_mem
    intro l
    exact (gamma G 3).zpow_mem (C.z_mem l) (C.c i l)
  have hcross5 : delta G Yword * delta G Zword ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hy hz
  have hcross4 : delta G Yword * delta G Zword ∈ AugPow G 4 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hcross5
  change delta G (Yword * Zword) - (Ysum + Zsum) ∈ AugPow G 4
  rw [delta_mul]
  have heq :
      (delta G Yword + delta G Zword + delta G Yword * delta G Zword) -
          (Ysum + Zsum) =
        (delta G Yword - Ysum) + (delta G Zword - Zsum) +
          delta G Yword * delta G Zword := by
    abel
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _ hyLinear4 hzLinear4) hcross4

theorem delta_xPower_sub_yLinear_mem_three (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) :
    delta G (C.x i ^ C.d i) -
        ∑ k, C.b i k • delta G (C.y k) ∈ AugPow G 3 := by
  let Ysum := ∑ k, C.b i k • delta G (C.y k)
  have hstructureError := delta_xStructureWord_sub_yLinear_mem_three C i
  have hstructure : delta G (xStructureWord C i) ∈ AugPow G 2 := by
    apply delta_gamma_mem 2
    dsimp only [xStructureWord]
    apply (gamma G 2).mul_mem
    · apply orderedProduct_mem
      intro k
      exact (gamma G 2).zpow_mem (C.y_mem k) (C.b i k)
    · apply orderedProduct_mem
      intro l
      exact (gamma G 2).zpow_mem
        (gamma_antitone (G := G) (by omega) (C.z_mem l)) (C.c i l)
  have hrem4 : delta G (xPowerRemainder C i : G) ∈ AugPow G 4 :=
    delta_gamma_mem 4 (xPowerRemainder C i).2
  have hrem3 : delta G (xPowerRemainder C i : G) ∈ AugPow G 3 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hrem4
  have hcross6 :
      delta G (xStructureWord C i) * delta G (xPowerRemainder C i : G) ∈
        AugPow G 6 := mul_mem_AugPow_all G hstructure hrem4
  have hcross3 :
      delta G (xStructureWord C i) * delta G (xPowerRemainder C i : G) ∈
        AugPow G 3 := AugPow_antitone_of_pos G (by omega) (by omega) hcross6
  change delta G (C.x i ^ C.d i) - Ysum ∈ AugPow G 3
  rw [x_power_eq_structure_mul_remainder C hclass i, delta_mul]
  have heq :
      (delta G (xStructureWord C i) + delta G (xPowerRemainder C i : G) +
          delta G (xStructureWord C i) * delta G (xPowerRemainder C i : G)) -
          Ysum =
        (delta G (xStructureWord C i) - Ysum) +
          delta G (xPowerRemainder C i : G) +
            delta G (xStructureWord C i) * delta G (xPowerRemainder C i : G) := by
    abel
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.add_mem _ hstructureError hrem3) hcross3

theorem delta_xPower_sub_yzLinear_mem_four (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) :
    delta G (C.x i ^ C.d i) -
        ((∑ k, C.b i k • delta G (C.y k)) +
          ∑ l, C.c i l • delta G (C.z l)) ∈ AugPow G 4 := by
  let L := (∑ k, C.b i k • delta G (C.y k)) +
    ∑ l, C.c i l • delta G (C.z l)
  have hstructureError := delta_xStructureWord_sub_yzLinear_mem_four C i
  have hstructure : delta G (xStructureWord C i) ∈ AugPow G 2 := by
    apply delta_gamma_mem 2
    dsimp only [xStructureWord]
    apply (gamma G 2).mul_mem
    · apply orderedProduct_mem
      intro k
      exact (gamma G 2).zpow_mem (C.y_mem k) (C.b i k)
    · apply orderedProduct_mem
      intro l
      exact (gamma G 2).zpow_mem
        (gamma_antitone (G := G) (by omega) (C.z_mem l)) (C.c i l)
  have hrem : delta G (xPowerRemainder C i : G) ∈ AugPow G 4 :=
    delta_gamma_mem 4 (xPowerRemainder C i).2
  have hcross6 :
      delta G (xStructureWord C i) * delta G (xPowerRemainder C i : G) ∈
        AugPow G 6 := mul_mem_AugPow_all G hstructure hrem
  have hcross4 :
      delta G (xStructureWord C i) * delta G (xPowerRemainder C i : G) ∈
        AugPow G 4 := AugPow_antitone_of_pos G (by omega) (by omega) hcross6
  change delta G (C.x i ^ C.d i) - L ∈ AugPow G 4
  rw [x_power_eq_structure_mul_remainder C hclass i, delta_mul]
  have heq :
      (delta G (xStructureWord C i) + delta G (xPowerRemainder C i : G) +
          delta G (xStructureWord C i) * delta G (xPowerRemainder C i : G)) -
          L =
        (delta G (xStructureWord C i) - L) +
          delta G (xPowerRemainder C i : G) +
            delta G (xStructureWord C i) * delta G (xPowerRemainder C i : G) := by
    abel
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _ hstructureError hrem) hcross4

theorem delta_commStructureWord_sub_linear_mem_six (p : StrictPair C.s) :
    delta G (commStructureWord C p) -
        ∑ l, C.alpha p.i p.j l • delta G (C.z l) ∈ AugPow G 6 := by
  unfold commStructureWord
  simpa using
    (delta_orderedProduct_zpow_sub_sum_mem_AugPow_twice_of_nonneg
      (G := G) (w := 3) (by omega) (fun l => C.z l)
      (fun l => C.alpha p.i p.j l)
      (fun l => delta_gamma_mem 3 (C.z_mem l))
      (fun l => C.alpha_nonneg p.i p.j l))

theorem delta_commPower_sub_zLinear_mem_four (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    delta G (commR (C.x p.i ^ C.d p.i) (C.x p.j)) -
        ∑ l, C.alpha p.i p.j l • delta G (C.z l) ∈ AugPow G 4 := by
  let Zsum := ∑ l, C.alpha p.i p.j l • delta G (C.z l)
  have hstructureError6 := delta_commStructureWord_sub_linear_mem_six C p
  have hstructureError4 : delta G (commStructureWord C p) - Zsum ∈
      AugPow G 4 := AugPow_antitone_of_pos G (by omega) (by omega) hstructureError6
  have hstructure : delta G (commStructureWord C p) ∈ AugPow G 3 := by
    apply delta_gamma_mem 3
    apply orderedProduct_mem
    intro l
    exact (gamma G 3).zpow_mem (C.z_mem l) (C.alpha p.i p.j l)
  have hrem : delta G (commPowerRemainder C p : G) ∈ AugPow G 4 :=
    delta_gamma_mem 4 (commPowerRemainder C p).2
  have hcross7 :
      delta G (commStructureWord C p) * delta G (commPowerRemainder C p : G) ∈
        AugPow G 7 := mul_mem_AugPow_all G hstructure hrem
  have hcross4 :
      delta G (commStructureWord C p) * delta G (commPowerRemainder C p : G) ∈
        AugPow G 4 := AugPow_antitone_of_pos G (by omega) (by omega) hcross7
  change delta G (commR (C.x p.i ^ C.d p.i) (C.x p.j)) - Zsum ∈ AugPow G 4
  rw [comm_power_eq_structure_mul_remainder C hclass p, delta_mul]
  have heq :
      (delta G (commStructureWord C p) + delta G (commPowerRemainder C p : G) +
          delta G (commStructureWord C p) *
            delta G (commPowerRemainder C p : G)) - Zsum =
        (delta G (commStructureWord C p) - Zsum) +
          delta G (commPowerRemainder C p : G) +
            delta G (commStructureWord C p) *
              delta G (commPowerRemainder C p : G) := by
    abel
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.add_mem _ hstructureError4 hrem) hcross4

theorem delta_commPower_sub_zLinear_add_remainder_mem_five
    (hclass : gamma G 5 = ⊥) (p : StrictPair C.s) :
    delta G (commR (C.x p.i ^ C.d p.i) (C.x p.j)) -
        ((∑ l, C.alpha p.i p.j l • delta G (C.z l)) +
          delta G (commPowerRemainder C p : G)) ∈ AugPow G 5 := by
  let Zsum := ∑ l, C.alpha p.i p.j l • delta G (C.z l)
  have hstructureError6 := delta_commStructureWord_sub_linear_mem_six C p
  have hstructureError5 : delta G (commStructureWord C p) - Zsum ∈
      AugPow G 5 := AugPow_antitone_of_pos G (by omega) (by omega) hstructureError6
  have hstructure : delta G (commStructureWord C p) ∈ AugPow G 3 := by
    apply delta_gamma_mem 3
    apply orderedProduct_mem
    intro l
    exact (gamma G 3).zpow_mem (C.z_mem l) (C.alpha p.i p.j l)
  have hrem : delta G (commPowerRemainder C p : G) ∈ AugPow G 4 :=
    delta_gamma_mem 4 (commPowerRemainder C p).2
  have hcross7 :
      delta G (commStructureWord C p) * delta G (commPowerRemainder C p : G) ∈
        AugPow G 7 := mul_mem_AugPow_all G hstructure hrem
  have hcross5 :
      delta G (commStructureWord C p) * delta G (commPowerRemainder C p : G) ∈
        AugPow G 5 := AugPow_antitone_of_pos G (by omega) (by omega) hcross7
  change delta G (commR (C.x p.i ^ C.d p.i) (C.x p.j)) -
    (Zsum + delta G (commPowerRemainder C p : G)) ∈ AugPow G 5
  rw [comm_power_eq_structure_mul_remainder C hclass p, delta_mul]
  have heq :
      (delta G (commStructureWord C p) + delta G (commPowerRemainder C p : G) +
          delta G (commStructureWord C p) *
            delta G (commPowerRemainder C p : G)) -
          (Zsum + delta G (commPowerRemainder C p : G)) =
        (delta G (commStructureWord C p) - Zsum) +
          delta G (commStructureWord C p) *
            delta G (commPowerRemainder C p : G) := by
    abel
  rw [heq]
  exact Submodule.add_mem _ hstructureError5 hcross5

theorem delta_powerComm_sub_zLinear_mem_four (hclass : gamma G 5 = ⊥)
    (i j : Fin C.s) (hij : i ≤ j) :
    delta G (commR (C.x i ^ C.d i) (C.x j)) -
        ∑ l, C.alpha i j l • delta G (C.z l) ∈ AugPow G 4 := by
  by_cases heq : i = j
  · subst j
    have hcomm : commR (C.x i ^ C.d i) (C.x i) = 1 := by
      simp only [commR]
      group
    rw [hcomm, delta_one]
    simp [C.alpha_diag]
  · have hlt : i < j := lt_of_le_of_ne hij heq
    exact delta_commPower_sub_zLinear_mem_four C hclass
      (StrictPair.mk i j hlt)

theorem powerLeft_normal_error_mem_five (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    delta G (C.x p.i ^ C.d p.i) * delta G (C.x p.j) -
      ((∑ k, C.b p.i k •
          (delta G (C.x p.j) * delta G (C.y k))) +
        (∑ l, C.c p.i l •
          (delta G (C.x p.j) * delta G (C.z l))) +
        (∑ l, C.alpha p.i p.j l • delta G (C.z l)) +
        delta G (commPowerRemainder C p : G) +
        ∑ l, C.alpha p.i p.j l •
          (delta G (C.x p.j) * delta G (C.z l))) ∈ AugPow G 5 := by
  let A := delta G (C.x p.i ^ C.d p.i)
  let Xj := delta G (C.x p.j)
  let Q := delta G (commR (C.x p.i ^ C.d p.i) (C.x p.j))
  let YZ := (∑ k, C.b p.i k • delta G (C.y k)) +
    ∑ l, C.c p.i l • delta G (C.z l)
  let Zalpha := ∑ l, C.alpha p.i p.j l • delta G (C.z l)
  let Beta := delta G (commPowerRemainder C p : G)
  have hA : A ∈ AugPow G 2 := delta_gamma_mem 2 (C.x_power_mem p.i)
  have hXj : Xj ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hQGroup : commR (C.x p.i ^ C.d p.i) (C.x p.j) ∈ gamma G 3 := by
    apply gamma_commutator_le (G := G) 2 1 (by omega) (by omega)
    exact commR_mem_commutator (C.x_power_mem p.i) (Subgroup.mem_top _)
  have hQ : Q ∈ AugPow G 3 := delta_gamma_mem 3 hQGroup
  have hAQ5 : A * Q ∈ AugPow G 5 := mul_mem_AugPow_all G hA hQ
  have hXjA3 : Xj * A ∈ AugPow G 3 := mul_mem_AugPow_all G hXj hA
  have hXjAQ6 : Xj * A * Q ∈ AugPow G 6 := mul_mem_AugPow_all G hXjA3 hQ
  have hXjAQ5 : Xj * A * Q ∈ AugPow G 5 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hXjAQ6
  have hinterchange : A * Xj - (Xj * A + Q + Xj * Q) ∈ AugPow G 5 := by
    have hsum := Submodule.add_mem (AugPow G 5) hAQ5 hXjAQ5
    have hdelta := delta_interchange
      (G := G) (C.x p.i ^ C.d p.i) (C.x p.j)
    change A * Xj = Xj * A + Q + A * Q + Xj * Q + Xj * A * Q at hdelta
    rw [hdelta]
    have heq :
        (Xj * A + Q + A * Q + Xj * Q + Xj * A * Q) -
            (Xj * A + Q + Xj * Q) = A * Q + Xj * A * Q := by
      abel
    rw [heq]
    exact hsum
  have hnormalA : A - YZ ∈ AugPow G 4 := by
    dsimp only [A, YZ]
    exact delta_xPower_sub_yzLinear_mem_four C hclass p.i
  have hnormalA5 : Xj * (A - YZ) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hXj hnormalA
  have hnormalQ5 : Q - (Zalpha + Beta) ∈ AugPow G 5 := by
    dsimp only [Q, Zalpha, Beta]
    exact delta_commPower_sub_zLinear_add_remainder_mem_five C hclass p
  have hnormalQ4 : Q - Zalpha ∈ AugPow G 4 := by
    dsimp only [Q, Zalpha]
    exact delta_commPower_sub_zLinear_mem_four C hclass p
  have hnormalXjQ5 : Xj * (Q - Zalpha) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hXj hnormalQ4
  have htotal := Submodule.add_mem (AugPow G 5)
    (Submodule.add_mem _ (Submodule.add_mem _ hinterchange hnormalA5) hnormalQ5)
    hnormalXjQ5
  have heq :
      A * Xj -
        ((∑ k, C.b p.i k • (Xj * delta G (C.y k))) +
          (∑ l, C.c p.i l • (Xj * delta G (C.z l))) +
          Zalpha + Beta + ∑ l, C.alpha p.i p.j l •
            (Xj * delta G (C.z l))) =
        (A * Xj - (Xj * A + Q + Xj * Q)) + Xj * (A - YZ) +
          (Q - (Zalpha + Beta)) + Xj * (Q - Zalpha) := by
    dsimp only [YZ, Zalpha]
    simp only [Finset.mul_sum, mul_smul_comm, mul_add, mul_sub]
    abel
  change A * Xj -
      ((∑ k, C.b p.i k • (Xj * delta G (C.y k))) +
        (∑ l, C.c p.i l • (Xj * delta G (C.z l))) +
        Zalpha + Beta + ∑ l, C.alpha p.i p.j l •
          (Xj * delta G (C.z l))) ∈ AugPow G 5
  rw [heq]
  exact htotal

/-- Formula (13.4) before passage to the quotient: the coordinate vector
`F_ij` represents the retained integral generator `d_i X_i X_j`. -/
theorem scaledQuadraticCoordinate_error_mem_five
    (hclass : gamma G 5 = ⊥) (p : WeakPair C.s) :
    (C.d p.i : ℤ) •
        (delta G (C.x p.i) * delta G (C.x p.j)) -
      (-(binomZ (C.d p.i) 2) •
          (delta G (C.x p.i) * delta G (C.x p.i) * delta G (C.x p.j)) -
        binomZ (C.d p.i) 3 •
          (delta G (C.x p.i) * delta G (C.x p.i) *
            delta G (C.x p.i) * delta G (C.x p.j)) +
        (∑ k, C.b p.i k •
          (delta G (C.x p.j) * delta G (C.y k))) +
        (∑ l, C.c p.i l •
          (delta G (C.x p.j) * delta G (C.z l))) +
        (if h : p.i < p.j then
          (∑ l, C.alpha p.i p.j l • delta G (C.z l)) +
          (∑ l, C.alpha p.i p.j l •
            (delta G (C.x p.j) * delta G (C.z l))) +
          delta G (commPowerRemainder C
            (StrictPair.mk p.i p.j h) : G)
        else 0)) ∈ AugPow G 5 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  let Xi := delta G (C.x i)
  let Xj := delta G (C.x j)
  let A := delta G (C.x i ^ C.d i)
  let body : ZG G :=
    (∑ k, C.b i k • (Xj * delta G (C.y k))) +
    (∑ l, C.c i l • (Xj * delta G (C.z l))) +
    (if h : i < j then
      (∑ l, C.alpha i j l • delta G (C.z l)) +
      (∑ l, C.alpha i j l • (Xj * delta G (C.z l))) +
      delta G (commPowerRemainder C (StrictPair.mk i j h) : G)
    else 0)
  have hXj : Xj ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have htrunc4 := xPowerCubicTruncation_error_mem_four C i
  have htrunc5 :
      ((C.d i : ℤ) • Xi + binomZ (C.d i) 2 • Xi ^ 2 +
          binomZ (C.d i) 3 • Xi ^ 3 - A) * Xj ∈ AugPow G 5 :=
    mul_mem_AugPow_all G htrunc4 hXj
  have hnormal : A * Xj - body ∈ AugPow G 5 := by
    by_cases h : i < j
    · let sp : StrictPair C.s := StrictPair.mk i j h
      have hp : sp.i = i ∧ sp.j = j := by simp [sp, StrictPair.i, StrictPair.j,
        StrictPair.mk]
      have hn := powerLeft_normal_error_mem_five C hclass sp
      dsimp only [sp, StrictPair.i, StrictPair.j, StrictPair.mk] at hn
      dsimp only [A, Xj, body]
      rw [dif_pos h]
      have hrearrange :
          (∑ k, C.b i k • (delta G (C.x j) * delta G (C.y k))) +
              (∑ l, C.c i l • (delta G (C.x j) * delta G (C.z l))) +
              ((∑ l, C.alpha i j l • delta G (C.z l)) +
                (∑ l, C.alpha i j l •
                  (delta G (C.x j) * delta G (C.z l))) +
                delta G (commPowerRemainder C (StrictPair.mk i j h) : G)) =
            (∑ k, C.b i k • (delta G (C.x j) * delta G (C.y k))) +
              (∑ l, C.c i l • (delta G (C.x j) * delta G (C.z l))) +
              (∑ l, C.alpha i j l • delta G (C.z l)) +
              delta G (commPowerRemainder C (StrictPair.mk i j h) : G) +
              ∑ l, C.alpha i j l •
                (delta G (C.x j) * delta G (C.z l)) := by
        abel
      rw [hrearrange]
      exact hn
    · have heq : i = j := le_antisymm hij (le_of_not_gt h)
      subst j
      have hA4 := delta_xPower_sub_yzLinear_mem_four C hclass i
      have hleft :
          Xi * (A - ((∑ k, C.b i k • delta G (C.y k)) +
            ∑ l, C.c i l • delta G (C.z l))) ∈ AugPow G 5 :=
        mul_mem_AugPow_all G (delta_mem_AugPow_one G _) hA4
      dsimp only [body]
      rw [dif_neg (lt_irrefl i)]
      dsimp only [Xi, Xj, A] at hleft ⊢
      have hcommute :
          delta G (C.x i ^ C.d i) * delta G (C.x i) =
            delta G (C.x i) * delta G (C.x i ^ C.d i) := by
        rw [← commute_iff_eq]
        have hs := (Commute.refl (C.x i)).pow_left (C.d i) |>.map
          (MonoidAlgebra.of ℤ G)
        exact (hs.sub_left (Commute.one_left _)).sub_right
          (Commute.one_right _)
      rw [hcommute]
      simpa only [mul_sub, mul_add, Finset.mul_sum, mul_smul_comm,
        add_zero] using hleft
  have htotal := Submodule.add_mem (AugPow G 5) htrunc5 hnormal
  dsimp only [Xi, Xj, A, body] at htotal ⊢
  simp only [WeakPair.i, WeakPair.j] at ⊢
  by_cases h : i < j
  · rw [dif_pos h] at htotal ⊢
    simp only [add_mul, sub_mul, smul_mul_assoc, pow_two] at htotal
    rw [show delta G (C.x i) ^ 3 =
      delta G (C.x i) * delta G (C.x i) * delta G (C.x i) by
        noncomm_ring] at htotal
    convert htotal using 1 <;> module
  · rw [dif_neg h] at htotal ⊢
    simp only [add_mul, sub_mul, smul_mul_assoc, pow_two] at htotal
    rw [show delta G (C.x i) ^ 3 =
      delta G (C.x i) * delta G (C.x i) * delta G (C.x i) by
        noncomm_ring] at htotal
    convert htotal using 1 <;> module

theorem relationII_error_mem_five (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    let r : ℤ := C.dRatio p.i p.j
    (r * binomZ (C.d p.i) 2) •
        (delta G (C.x p.i) * delta G (C.x p.i) * delta G (C.x p.j)) -
      binomZ (C.d p.j) 2 •
        (delta G (C.x p.i) * delta G (C.x p.j) * delta G (C.x p.j)) +
      (∑ k, C.b p.j k •
        (delta G (C.x p.i) * delta G (C.y k))) -
      r • (∑ k, C.b p.i k •
        (delta G (C.x p.j) * delta G (C.y k))) -
      r • (∑ l, C.alpha p.i p.j l • delta G (C.z l)) +
      (r * binomZ (C.d p.i) 3) •
        (delta G (C.x p.i) * delta G (C.x p.i) *
          delta G (C.x p.i) * delta G (C.x p.j)) -
      binomZ (C.d p.j) 3 •
        (delta G (C.x p.i) * delta G (C.x p.j) *
          delta G (C.x p.j) * delta G (C.x p.j)) -
      r • (∑ l, C.alpha p.i p.j l •
        (delta G (C.x p.j) * delta G (C.z l))) +
      (∑ l, C.c p.j l •
        (delta G (C.x p.i) * delta G (C.z l))) -
      r • (∑ l, C.c p.i l •
        (delta G (C.x p.j) * delta G (C.z l))) -
      r • delta G (commPowerRemainder C p : G) ∈ AugPow G 5 := by
  dsimp only
  let r : ℤ := C.dRatio p.i p.j
  let Xi := delta G (C.x p.i)
  let Xj := delta G (C.x p.j)
  let Ai := delta G (C.x p.i ^ C.d p.i)
  let Aj := delta G (C.x p.j ^ C.d p.j)
  let Nj :=
    (∑ k, C.b p.j k • (Xi * delta G (C.y k))) +
      ∑ l, C.c p.j l • (Xi * delta G (C.z l))
  let Ni :=
    (∑ k, C.b p.i k • (Xj * delta G (C.y k))) +
      (∑ l, C.c p.i l • (Xj * delta G (C.z l))) +
      (∑ l, C.alpha p.i p.j l • delta G (C.z l)) +
      delta G (commPowerRemainder C p : G) +
      ∑ l, C.alpha p.i p.j l • (Xj * delta G (C.z l))
  let P :=
    (r * binomZ (C.d p.i) 2) • (Xi * Xi * Xj) -
      binomZ (C.d p.j) 2 • (Xi * Xj * Xj) +
      (r * binomZ (C.d p.i) 3) • (Xi * Xi * Xi * Xj) -
      binomZ (C.d p.j) 3 • (Xi * Xj * Xj * Xj)
  have hXi : Xi ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hXj : Xj ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hEi4 :
      (C.d p.i : ℤ) • Xi + binomZ (C.d p.i) 2 • Xi ^ 2 +
          binomZ (C.d p.i) 3 • Xi ^ 3 - Ai ∈ AugPow G 4 := by
    dsimp only [Xi, Ai]
    exact xPowerCubicTruncation_error_mem_four C p.i
  have hEj4 :
      (C.d p.j : ℤ) • Xj + binomZ (C.d p.j) 2 • Xj ^ 2 +
          binomZ (C.d p.j) 3 • Xj ^ 3 - Aj ∈ AugPow G 4 := by
    dsimp only [Xj, Aj]
    exact xPowerCubicTruncation_error_mem_four C p.j
  have hEi5 :
      ((C.d p.i : ℤ) • Xi + binomZ (C.d p.i) 2 • Xi ^ 2 +
          binomZ (C.d p.i) 3 • Xi ^ 3 - Ai) * Xj ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hEi4 hXj
  have hEj5 :
      Xi * ((C.d p.j : ℤ) • Xj + binomZ (C.d p.j) 2 • Xj ^ 2 +
          binomZ (C.d p.j) 3 • Xj ^ 3 - Aj) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hXi hEj4
  have hscaledEi5 := Submodule.smul_mem (AugPow G 5) r hEi5
  have hbinRaw := Submodule.sub_mem (AugPow G 5) hscaledEi5 hEj5
  have hratioNat := d_mul_dRatio (C := C) p.2.le
  have hratio : r * (C.d p.i : ℤ) = (C.d p.j : ℤ) := by
    dsimp only [r]
    rw [mul_comm]
    exact_mod_cast hratioNat
  have hbinomial : Xi * Aj - r • (Ai * Xj) + P ∈ AugPow G 5 := by
    have heq :
        r • (((C.d p.i : ℤ) • Xi + binomZ (C.d p.i) 2 • Xi ^ 2 +
              binomZ (C.d p.i) 3 • Xi ^ 3 - Ai) * Xj) -
          Xi * ((C.d p.j : ℤ) • Xj + binomZ (C.d p.j) 2 • Xj ^ 2 +
              binomZ (C.d p.j) 3 • Xj ^ 3 - Aj) =
          Xi * Aj - r • (Ai * Xj) + P := by
      dsimp only [P]
      rw [show Xi ^ 2 = Xi * Xi by simp [pow_two],
        show Xi ^ 3 = Xi * Xi * Xi by noncomm_ring,
        show Xj ^ 2 = Xj * Xj by simp [pow_two],
        show Xj ^ 3 = Xj * Xj * Xj by noncomm_ring]
      simp only [add_mul, sub_mul, mul_add, mul_sub, smul_add, smul_sub,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [hratio]
      abel
    rw [← heq]
    exact hbinRaw
  have hnormalJ4 :
      Aj - ((∑ k, C.b p.j k • delta G (C.y k)) +
        ∑ l, C.c p.j l • delta G (C.z l)) ∈ AugPow G 4 := by
    dsimp only [Aj]
    exact delta_xPower_sub_yzLinear_mem_four C hclass p.j
  have hnormalJ : Xi * Aj - Nj ∈ AugPow G 5 := by
    have hmul := mul_mem_AugPow_all G hXi hnormalJ4
    have heq :
        Xi * (Aj - ((∑ k, C.b p.j k • delta G (C.y k)) +
          ∑ l, C.c p.j l • delta G (C.z l))) = Xi * Aj - Nj := by
      dsimp only [Nj]
      simp only [mul_sub, mul_add, Finset.mul_sum, mul_smul_comm]
    rw [← heq]
    exact hmul
  have hnormalI : Ai * Xj - Ni ∈ AugPow G 5 := by
    dsimp only [Ai, Xj, Ni]
    exact powerLeft_normal_error_mem_five C hclass p
  have hscaledNormalI := Submodule.smul_mem (AugPow G 5) r hnormalI
  have htotal := Submodule.add_mem (AugPow G 5)
    (Submodule.sub_mem _ hbinomial hnormalJ) hscaledNormalI
  have heq :
      P + Nj - r • Ni =
        (Xi * Aj - r • (Ai * Xj) + P) - (Xi * Aj - Nj) +
          r • (Ai * Xj - Ni) := by
    simp only [smul_sub]
    abel
  change
    (r * binomZ (C.d p.i) 2) • (Xi * Xi * Xj) -
        binomZ (C.d p.j) 2 • (Xi * Xj * Xj) +
      (∑ k, C.b p.j k • (Xi * delta G (C.y k))) -
      r • (∑ k, C.b p.i k • (Xj * delta G (C.y k))) -
      r • (∑ l, C.alpha p.i p.j l • delta G (C.z l)) +
      (r * binomZ (C.d p.i) 3) • (Xi * Xi * Xi * Xj) -
      binomZ (C.d p.j) 3 • (Xi * Xj * Xj * Xj) -
      r • (∑ l, C.alpha p.i p.j l • (Xj * delta G (C.z l))) +
      (∑ l, C.c p.j l • (Xi * delta G (C.z l))) -
      r • (∑ l, C.c p.i l • (Xj * delta G (C.z l))) -
      r • delta G (commPowerRemainder C p : G) ∈ AugPow G 5
  have htarget :
      (r * binomZ (C.d p.i) 2) • (Xi * Xi * Xj) -
          binomZ (C.d p.j) 2 • (Xi * Xj * Xj) +
        (∑ k, C.b p.j k • (Xi * delta G (C.y k))) -
        r • (∑ k, C.b p.i k • (Xj * delta G (C.y k))) -
        r • (∑ l, C.alpha p.i p.j l • delta G (C.z l)) +
        (r * binomZ (C.d p.i) 3) • (Xi * Xi * Xi * Xj) -
        binomZ (C.d p.j) 3 • (Xi * Xj * Xj * Xj) -
        r • (∑ l, C.alpha p.i p.j l • (Xj * delta G (C.z l))) +
        (∑ l, C.c p.j l • (Xi * delta G (C.z l))) -
        r • (∑ l, C.c p.i l • (Xj * delta G (C.z l))) -
      r • delta G (commPowerRemainder C p : G) = P + Nj - r • Ni := by
    dsimp only [P, Nj, Ni]
    simp only [smul_add]
    abel
  rw [htarget, heq]
  exact htotal

/-- Power in the rightmost position, without index-order assumptions. -/
theorem powerAtRight_error_mem_five (hclass : gamma G 5 = ⊥)
    (i j k : Fin C.s) :
    (C.d k : ℤ) •
        (delta G (C.x i) * delta G (C.x j) * delta G (C.x k)) +
      binomZ (C.d k) 2 •
        (delta G (C.x i) * delta G (C.x j) *
          delta G (C.x k) * delta G (C.x k)) -
      ∑ l, C.b k l •
        (delta G (C.x i) * delta G (C.x j) * delta G (C.y l)) ∈
        AugPow G 5 := by
  let pre := delta G (C.x i) * delta G (C.x j)
  let X := delta G (C.x k)
  let Ysum := ∑ l, C.b k l • delta G (C.y l)
  have hpre : pre ∈ AugPow G 2 :=
    mul_mem_AugPow_all G (delta_mem_AugPow_one G _)
      (delta_mem_AugPow_one G _)
  have hX : X ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have htail3 := cubicBinomialTail_mem_AugPow_three (G := G)
    hX (C.d k) (C.d_ge_two k)
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.x k) (C.d_ge_two k)
  have htrunc3 :
      (C.d k : ℤ) • X + binomZ (C.d k) 2 • X ^ 2 -
          delta G (C.x k ^ C.d k) ∈ AugPow G 3 := by
    rw [hlinear]
    have heq :
        (delta G (C.x k ^ C.d k) - X ^ C.d k -
              higherBinomial X (C.d k)) +
              binomZ (C.d k) 2 • X ^ 2 -
            delta G (C.x k ^ C.d k) =
          -(X ^ C.d k + higherBinomial X (C.d k) -
            binomZ (C.d k) 2 • X ^ 2) := by
      abel
    rw [heq]
    exact Submodule.neg_mem _ htail3
  have hnormal3 : delta G (C.x k ^ C.d k) - Ysum ∈ AugPow G 3 := by
    dsimp only [Ysum]
    exact delta_xPower_sub_yLinear_mem_three C hclass k
  have hfirst :
      pre * ((C.d k : ℤ) • X + binomZ (C.d k) 2 • X ^ 2 -
        delta G (C.x k ^ C.d k)) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpre htrunc3
  have hsecond : pre * (delta G (C.x k ^ C.d k) - Ysum) ∈
      AugPow G 5 := mul_mem_AugPow_all G hpre hnormal3
  have htotal := Submodule.add_mem (AugPow G 5) hfirst hsecond
  have heq :
      (C.d k : ℤ) • (pre * X) +
          binomZ (C.d k) 2 • (pre * X * X) -
          ∑ l, C.b k l • (pre * delta G (C.y l)) =
        pre * ((C.d k : ℤ) • X + binomZ (C.d k) 2 • X ^ 2 -
          delta G (C.x k ^ C.d k)) +
        pre * (delta G (C.x k ^ C.d k) - Ysum) := by
    dsimp only [Ysum]
    simp only [mul_add, mul_sub, Finset.mul_sum, mul_smul_comm, pow_two,
      mul_assoc]
    abel
  change (C.d k : ℤ) • (pre * X) +
      binomZ (C.d k) 2 • (pre * X * X) -
      ∑ l, C.b k l • (pre * delta G (C.y l)) ∈ AugPow G 5
  rw [heq]
  exact htotal

theorem xPowerTruncation_error_mem_three (i : Fin C.s) :
    (C.d i : ℤ) • delta G (C.x i) +
        binomZ (C.d i) 2 • delta G (C.x i) ^ 2 -
      delta G (C.x i ^ C.d i) ∈ AugPow G 3 := by
  let X := delta G (C.x i)
  have hX : X ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have htail3 := cubicBinomialTail_mem_AugPow_three (G := G)
    hX (C.d i) (C.d_ge_two i)
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.x i) (C.d_ge_two i)
  change (C.d i : ℤ) • X + binomZ (C.d i) 2 • X ^ 2 -
    delta G (C.x i ^ C.d i) ∈ AugPow G 3
  rw [hlinear]
  have heq :
      (delta G (C.x i ^ C.d i) - X ^ C.d i -
            higherBinomial X (C.d i)) + binomZ (C.d i) 2 • X ^ 2 -
          delta G (C.x i ^ C.d i) =
        -(X ^ C.d i + higherBinomial X (C.d i) -
          binomZ (C.d i) 2 • X ^ 2) := by
    abel
  rw [heq]
  exact Submodule.neg_mem _ htail3

theorem relationVI_error_mem_five (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    (C.d q.j : ℤ) •
        (delta G (C.x q.i) * delta G (C.x q.j) * delta G (C.x q.k)) +
      binomZ (C.d q.j) 2 •
        (delta G (C.x q.i) * delta G (C.x q.j) *
          delta G (C.x q.j) * delta G (C.x q.k)) -
      ∑ l, C.b q.j l •
        (delta G (C.x q.i) * delta G (C.x q.k) * delta G (C.y l)) -
      ∑ l, C.alpha q.j q.k l •
        (delta G (C.x q.i) * delta G (C.z l)) ∈ AugPow G 5 := by
  by_cases heqjk : q.j = q.k
  · have hright := powerAtRight_error_mem_five C hclass q.i q.j q.j
    rw [← heqjk]
    simpa [C.alpha_diag] using hright
  · have hjk : q.j < q.k := lt_of_le_of_ne q.2.2 heqjk
    let p : StrictPair C.s := StrictPair.mk q.j q.k hjk
    let Xi := delta G (C.x q.i)
    let Xj := delta G (C.x q.j)
    let Xk := delta G (C.x q.k)
    let A := delta G (C.x q.j ^ C.d q.j)
    let Q := delta G (commR (C.x q.j ^ C.d q.j) (C.x q.k))
    let Ysum := ∑ l, C.b q.j l • delta G (C.y l)
    let Zsum := ∑ l, C.alpha q.j q.k l • delta G (C.z l)
    have hXi : Xi ∈ AugPow G 1 := delta_mem_AugPow_one G _
    have hXj : Xj ∈ AugPow G 1 := delta_mem_AugPow_one G _
    have hXk : Xk ∈ AugPow G 1 := delta_mem_AugPow_one G _
    have hA : A ∈ AugPow G 2 := delta_gamma_mem 2 (C.x_power_mem q.j)
    have hcommMem : commR (C.x q.j ^ C.d q.j) (C.x q.k) ∈ gamma G 3 := by
      apply gamma_commutator_le (G := G) 2 1 (by omega) (by omega)
      exact commR_mem_commutator (C.x_power_mem q.j) (Subgroup.mem_top _)
    have hQ : Q ∈ AugPow G 3 := delta_gamma_mem 3 hcommMem
    have htrunc3 :
        (C.d q.j : ℤ) • Xj + binomZ (C.d q.j) 2 • Xj ^ 2 - A ∈
          AugPow G 3 := by
      dsimp only [Xj, A]
      exact xPowerTruncation_error_mem_three C q.j
    have hbinLeft4 :
        Xi * ((C.d q.j : ℤ) • Xj + binomZ (C.d q.j) 2 • Xj ^ 2 - A) ∈
          AugPow G 4 := mul_mem_AugPow_all G hXi htrunc3
    have hbinomial :
        Xi * ((C.d q.j : ℤ) • Xj + binomZ (C.d q.j) 2 • Xj ^ 2 - A) * Xk ∈
          AugPow G 5 := mul_mem_AugPow_all G hbinLeft4 hXk
    have hAQ5 : A * Q ∈ AugPow G 5 := mul_mem_AugPow_all G hA hQ
    have hXiAQ6 : Xi * (A * Q) ∈ AugPow G 6 :=
      mul_mem_AugPow_all G hXi hAQ5
    have hXiAQ5 : Xi * (A * Q) ∈ AugPow G 5 :=
      AugPow_antitone_of_pos G (by omega) (by omega) hXiAQ6
    have hXkQ4 : Xk * Q ∈ AugPow G 4 := mul_mem_AugPow_all G hXk hQ
    have hXiXkQ5 : Xi * (Xk * Q) ∈ AugPow G 5 :=
      mul_mem_AugPow_all G hXi hXkQ4
    have hXkA3 : Xk * A ∈ AugPow G 3 := mul_mem_AugPow_all G hXk hA
    have hXkAQ6 : Xk * A * Q ∈ AugPow G 6 :=
      mul_mem_AugPow_all G hXkA3 hQ
    have hXiXkAQ7 : Xi * (Xk * A * Q) ∈ AugPow G 7 :=
      mul_mem_AugPow_all G hXi hXkAQ6
    have hXiXkAQ5 : Xi * (Xk * A * Q) ∈ AugPow G 5 :=
      AugPow_antitone_of_pos G (by omega) (by omega) hXiXkAQ7
    have hinterchange : Xi * A * Xk - (Xi * Xk * A + Xi * Q) ∈ AugPow G 5 := by
      have hsum := Submodule.add_mem (AugPow G 5)
        (Submodule.add_mem _ hXiAQ5 hXiXkQ5) hXiXkAQ5
      have hdelta := delta_interchange
        (G := G) (C.x q.j ^ C.d q.j) (C.x q.k)
      change Xi * A * Xk - (Xi * Xk * A + Xi * Q) ∈ AugPow G 5
      have hrewrite :
          Xi * A * Xk =
            Xi * (Xk * A + Q + A * Q + Xk * Q + Xk * A * Q) := by
        rw [mul_assoc]
        change Xi *
            (delta G (C.x q.j ^ C.d q.j) * delta G (C.x q.k)) = _
        rw [hdelta]
      rw [hrewrite]
      have heq :
          Xi * (Xk * A + Q + A * Q + Xk * Q + Xk * A * Q) -
              (Xi * Xk * A + Xi * Q) =
            Xi * (A * Q) + Xi * (Xk * Q) + Xi * (Xk * A * Q) := by
        noncomm_ring
      rw [heq]
      exact hsum
    have hnormalY : A - Ysum ∈ AugPow G 3 := by
      dsimp only [A, Ysum]
      exact delta_xPower_sub_yLinear_mem_three C hclass q.j
    have hXiXk2 : Xi * Xk ∈ AugPow G 2 := mul_mem_AugPow_all G hXi hXk
    have hnormalY5 : Xi * Xk * (A - Ysum) ∈ AugPow G 5 :=
      mul_mem_AugPow_all G hXiXk2 hnormalY
    have hnormalQ : Q - Zsum ∈ AugPow G 4 := by
      dsimp only [Q, Zsum, p]
      exact delta_commPower_sub_zLinear_mem_four C hclass
        (StrictPair.mk q.j q.k hjk)
    have hnormalQ5 : Xi * (Q - Zsum) ∈ AugPow G 5 :=
      mul_mem_AugPow_all G hXi hnormalQ
    have htotal := Submodule.add_mem (AugPow G 5)
      (Submodule.add_mem _ (Submodule.add_mem _ hbinomial hinterchange) hnormalY5)
      hnormalQ5
    have heq :
        (C.d q.j : ℤ) • (Xi * Xj * Xk) +
            binomZ (C.d q.j) 2 • (Xi * Xj * Xj * Xk) -
            ∑ l, C.b q.j l • (Xi * Xk * delta G (C.y l)) -
            ∑ l, C.alpha q.j q.k l • (Xi * delta G (C.z l)) =
          Xi * ((C.d q.j : ℤ) • Xj + binomZ (C.d q.j) 2 • Xj ^ 2 - A) * Xk +
            (Xi * A * Xk - (Xi * Xk * A + Xi * Q)) +
            Xi * Xk * (A - Ysum) + Xi * (Q - Zsum) := by
      dsimp only [Ysum, Zsum]
      simp only [mul_add, mul_sub, add_mul, sub_mul, Finset.mul_sum,
        mul_smul_comm, smul_mul_assoc, pow_two, mul_assoc]
      abel
    change (C.d q.j : ℤ) • (Xi * Xj * Xk) +
        binomZ (C.d q.j) 2 • (Xi * Xj * Xj * Xk) -
        ∑ l, C.b q.j l • (Xi * Xk * delta G (C.y l)) -
        ∑ l, C.alpha q.j q.k l • (Xi * delta G (C.z l)) ∈ AugPow G 5
    rw [heq]
    exact htotal

theorem yyInterchange_error_mem_five
    (k l : Fin C.t) :
    delta G (C.y l) * delta G (C.y k) -
      (delta G (C.y (sortedWeakPair k l).i) *
          delta G (C.y (sortedWeakPair k l).j) +
        if h : k < l then
          delta G (yyCommutator C (StrictPair.mk k l h) : G)
        else 0) ∈ AugPow G 5 := by
  by_cases hkl : k < l
  · have htarget :
        delta G (C.y (sortedWeakPair k l).i) *
            delta G (C.y (sortedWeakPair k l).j) +
          (if h : k < l then
            delta G (yyCommutator C (StrictPair.mk k l h) : G)
          else 0) =
        delta G (C.y k) * delta G (C.y l) +
          delta G (commR (C.y l) (C.y k)) := by
      rw [sortedWeakPair_of_le k l hkl.le]
      change delta G (C.y k) * delta G (C.y l) +
          (if h : k < l then delta G (commR (C.y l) (C.y k)) else 0) = _
      rw [dif_pos hkl]
    rw [htarget]
    let Yl := delta G (C.y l)
    let Yk := delta G (C.y k)
    let Q := delta G (commR (C.y l) (C.y k))
    have hYl : Yl ∈ AugPow G 2 := delta_gamma_mem 2 (C.y_mem l)
    have hYk : Yk ∈ AugPow G 2 := delta_gamma_mem 2 (C.y_mem k)
    have hcomm : commR (C.y l) (C.y k) ∈ gamma G 4 := by
      apply gamma_commutator_le (G := G) 2 2 (by omega) (by omega)
      exact commR_mem_commutator (C.y_mem l) (C.y_mem k)
    have hQ : Q ∈ AugPow G 4 := delta_gamma_mem 4 hcomm
    have hYlQ6 : Yl * Q ∈ AugPow G 6 := mul_mem_AugPow_all G hYl hQ
    have hYkQ6 : Yk * Q ∈ AugPow G 6 := mul_mem_AugPow_all G hYk hQ
    have hYkYl4 : Yk * Yl ∈ AugPow G 4 := mul_mem_AugPow_all G hYk hYl
    have htriple8 : Yk * Yl * Q ∈ AugPow G 8 :=
      mul_mem_AugPow_all G hYkYl4 hQ
    have hYlQ5 : Yl * Q ∈ AugPow G 5 :=
      AugPow_antitone_of_pos G (by omega) (by omega) hYlQ6
    have hYkQ5 : Yk * Q ∈ AugPow G 5 :=
      AugPow_antitone_of_pos G (by omega) (by omega) hYkQ6
    have htriple5 : Yk * Yl * Q ∈ AugPow G 5 :=
      AugPow_antitone_of_pos G (by omega) (by omega) htriple8
    have hsum := Submodule.add_mem (AugPow G 5)
      (Submodule.add_mem _ hYlQ5 hYkQ5) htriple5
    change Yl * Yk - (Yk * Yl + Q) ∈ AugPow G 5
    have hdelta := delta_interchange (G := G) (C.y l) (C.y k)
    change Yl * Yk = Yk * Yl + Q + Yl * Q + Yk * Q + Yk * Yl * Q at hdelta
    rw [hdelta]
    have heq :
        (Yk * Yl + Q + Yl * Q + Yk * Q + Yk * Yl * Q) -
            (Yk * Yl + Q) = Yl * Q + Yk * Q + Yk * Yl * Q := by
      abel
    rw [heq]
    exact hsum
  · by_cases hlk : l < k
    · have htarget :
          delta G (C.y (sortedWeakPair k l).i) *
              delta G (C.y (sortedWeakPair k l).j) +
            (if h : k < l then
              delta G (yyCommutator C (StrictPair.mk k l h) : G)
            else 0) = delta G (C.y l) * delta G (C.y k) := by
        rw [sortedWeakPair_of_lt k l hlk]
        change delta G (C.y l) * delta G (C.y k) +
          (if h : k < l then
            delta G (yyCommutator C (StrictPair.mk k l h) : G) else 0) = _
        rw [dif_neg hkl, add_zero]
      rw [htarget, sub_self]
      exact Submodule.zero_mem _
    · have hEq : k = l := le_antisymm (le_of_not_gt hlk) (le_of_not_gt hkl)
      subst l
      have htarget :
          delta G (C.y (sortedWeakPair k k).i) *
              delta G (C.y (sortedWeakPair k k).j) +
            (if h : k < k then
              delta G (yyCommutator C (StrictPair.mk k k h) : G)
            else 0) = delta G (C.y k) * delta G (C.y k) := by
        rw [sortedWeakPair_of_le k k le_rfl]
        simp only [lt_self_iff_false, ↓reduceDIte, add_zero]
        rfl
      rw [htarget, sub_self]
      exact Submodule.zero_mem _

theorem delta_yyCommutator_mem_three (p : StrictPair C.t) :
    delta G (yyCommutator C p : G) ∈ AugPow G 3 :=
  AugPow_antitone_of_pos G (by omega) (by omega)
    (delta_gamma_mem 4 (yyCommutator C p).2)

theorem relationIII_error_mem_five (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    (C.d i : ℤ) • (delta G (C.x i) * delta G (C.y k)) +
      binomZ (C.d i) 2 •
        (delta G (C.x i) * delta G (C.x i) * delta G (C.y k)) -
      ∑ l, C.b i l •
        (delta G (C.y (sortedWeakPair k l).i) *
          delta G (C.y (sortedWeakPair k l).j)) -
      (∑ l, if h : k < l then
        C.b i l • delta G (yyCommutator C (StrictPair.mk k l h) : G)
      else 0) ∈ AugPow G 5 := by
  let X := delta G (C.x i)
  let Yk := delta G (C.y k)
  let A := delta G (C.x i ^ C.d i)
  let Ysum := ∑ l, C.b i l • delta G (C.y l)
  let Ssum := ∑ l, C.b i l •
    (delta G (C.y (sortedWeakPair k l).i) *
      delta G (C.y (sortedWeakPair k l).j))
  let Ksum : ZG G := ∑ l, if h : k < l then
    C.b i l • delta G (yyCommutator C (StrictPair.mk k l h) : G)
    else 0
  have hYk : Yk ∈ AugPow G 2 := delta_gamma_mem 2 (C.y_mem k)
  have htrunc3 :
      (C.d i : ℤ) • X + binomZ (C.d i) 2 • X ^ 2 - A ∈ AugPow G 3 := by
    dsimp only [X, A]
    exact xPowerTruncation_error_mem_three C i
  have hbinomial :
      ((C.d i : ℤ) • X + binomZ (C.d i) 2 • X ^ 2 - A) * Yk ∈
        AugPow G 5 := mul_mem_AugPow_all G htrunc3 hYk
  have hnormal3 : A - Ysum ∈ AugPow G 3 := by
    dsimp only [A, Ysum]
    exact delta_xPower_sub_yLinear_mem_three C hclass i
  have hnormal : (A - Ysum) * Yk ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hnormal3 hYk
  have hinterchange : Ysum * Yk - (Ssum + Ksum) ∈ AugPow G 5 := by
    have hsum :
        ∑ l, C.b i l •
          (delta G (C.y l) * delta G (C.y k) -
            (delta G (C.y (sortedWeakPair k l).i) *
                delta G (C.y (sortedWeakPair k l).j) +
              if h : k < l then
                delta G (yyCommutator C (StrictPair.mk k l h) : G)
              else 0)) ∈ AugPow G 5 := by
      apply Submodule.sum_mem
      intro l _
      exact Submodule.smul_mem _ _ (yyInterchange_error_mem_five C k l)
    have heq :
        Ysum * Yk - (Ssum + Ksum) =
          ∑ l, C.b i l •
            (delta G (C.y l) * delta G (C.y k) -
              (delta G (C.y (sortedWeakPair k l).i) *
                  delta G (C.y (sortedWeakPair k l).j) +
                if h : k < l then
                  delta G (yyCommutator C (StrictPair.mk k l h) : G)
                else 0)) := by
      have hK :
          (∑ l, C.b i l •
            (if h : k < l then
              delta G (yyCommutator C (StrictPair.mk k l h) : G)
            else 0)) = Ksum := by
        dsimp only [Ksum]
        apply Finset.sum_congr rfl
        intro l _
        split <;> simp
      dsimp only [Ysum, Ssum]
      rw [← hK]
      simp only [Finset.sum_mul, smul_mul_assoc, smul_sub, smul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    rw [heq]
    exact hsum
  have htotal := Submodule.add_mem (AugPow G 5)
    (Submodule.add_mem _ hbinomial hnormal) hinterchange
  have heq :
      (C.d i : ℤ) • (X * Yk) +
          binomZ (C.d i) 2 • (X * X * Yk) - Ssum - Ksum =
        ((C.d i : ℤ) • X + binomZ (C.d i) 2 • X ^ 2 - A) * Yk +
          (A - Ysum) * Yk + (Ysum * Yk - (Ssum + Ksum)) := by
    simp only [add_mul, sub_mul, smul_mul_assoc, pow_two, mul_assoc]
    abel
  change (C.d i : ℤ) • (X * Yk) +
      binomZ (C.d i) 2 • (X * X * Yk) - Ssum - Ksum ∈ AugPow G 5
  rw [heq]
  exact htotal

theorem relationV_error_mem_five (hclass : gamma G 5 = ⊥)
    (q : WeakTriple C.s) :
    (C.d q.i : ℤ) •
        (delta G (C.x q.i) * delta G (C.x q.j) * delta G (C.x q.k)) +
      binomZ (C.d q.i) 2 •
        (delta G (C.x q.i) * delta G (C.x q.i) *
          delta G (C.x q.j) * delta G (C.x q.k)) -
      ∑ l, C.b q.i l •
        (delta G (C.x q.j) * delta G (C.x q.k) * delta G (C.y l)) -
      ∑ l, C.alpha q.i q.k l •
        (delta G (C.x q.j) * delta G (C.z l)) -
      ∑ l, C.alpha q.i q.j l •
        (delta G (C.x q.k) * delta G (C.z l)) -
      delta G (triplePowerCommutator C q : G) ∈ AugPow G 5 := by
  let Xi := delta G (C.x q.i)
  let Xj := delta G (C.x q.j)
  let Xk := delta G (C.x q.k)
  let A := delta G (C.x q.i ^ C.d q.i)
  let Qij := delta G (commR (C.x q.i ^ C.d q.i) (C.x q.j))
  let Qik := delta G (commR (C.x q.i ^ C.d q.i) (C.x q.k))
  let T := delta G (triplePowerCommutator C q : G)
  let Ysum := ∑ l, C.b q.i l • delta G (C.y l)
  let Zij := ∑ l, C.alpha q.i q.j l • delta G (C.z l)
  let Zik := ∑ l, C.alpha q.i q.k l • delta G (C.z l)
  have hXi : Xi ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hXj : Xj ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hXk : Xk ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hA : A ∈ AugPow G 2 := delta_gamma_mem 2 (C.x_power_mem q.i)
  have hQijGroup : commR (C.x q.i ^ C.d q.i) (C.x q.j) ∈ gamma G 3 := by
    apply gamma_commutator_le (G := G) 2 1 (by omega) (by omega)
    exact commR_mem_commutator (C.x_power_mem q.i) (Subgroup.mem_top _)
  have hQikGroup : commR (C.x q.i ^ C.d q.i) (C.x q.k) ∈ gamma G 3 := by
    apply gamma_commutator_le (G := G) 2 1 (by omega) (by omega)
    exact commR_mem_commutator (C.x_power_mem q.i) (Subgroup.mem_top _)
  have hQij : Qij ∈ AugPow G 3 := delta_gamma_mem 3 hQijGroup
  have hQik : Qik ∈ AugPow G 3 := delta_gamma_mem 3 hQikGroup
  have hT : T ∈ AugPow G 4 := delta_gamma_mem 4 (triplePowerCommutator C q).2
  have interchange21 (j : Fin C.s)
      (Qj : ZG G) (hQj : Qj = delta G (commR (C.x q.i ^ C.d q.i) (C.x j)))
      (hQj3 : Qj ∈ AugPow G 3) :
      A * delta G (C.x j) - (delta G (C.x j) * A + Qj) ∈ AugPow G 4 := by
    subst Qj
    have hAQ5 : A * delta G (commR (C.x q.i ^ C.d q.i) (C.x j)) ∈
        AugPow G 5 := mul_mem_AugPow_all G hA hQj3
    have hAQ4 : A * delta G (commR (C.x q.i ^ C.d q.i) (C.x j)) ∈
        AugPow G 4 := AugPow_antitone_of_pos G (by omega) (by omega) hAQ5
    have hXjQ4 : delta G (C.x j) *
        delta G (commR (C.x q.i ^ C.d q.i) (C.x j)) ∈ AugPow G 4 :=
      mul_mem_AugPow_all G (delta_mem_AugPow_one G _) hQj3
    have hXA3 : delta G (C.x j) * A ∈ AugPow G 3 :=
      mul_mem_AugPow_all G (delta_mem_AugPow_one G _) hA
    have hXAQ6 : delta G (C.x j) * A *
        delta G (commR (C.x q.i ^ C.d q.i) (C.x j)) ∈ AugPow G 6 :=
      mul_mem_AugPow_all G hXA3 hQj3
    have hXAQ4 : delta G (C.x j) * A *
        delta G (commR (C.x q.i ^ C.d q.i) (C.x j)) ∈ AugPow G 4 :=
      AugPow_antitone_of_pos G (by omega) (by omega) hXAQ6
    exact delta_interchange_error_mem_AugPow (G := G) 4
      (C.x q.i ^ C.d q.i) (C.x j) hAQ4 hXjQ4 hXAQ4
  have hEij4 : A * Xj - (Xj * A + Qij) ∈ AugPow G 4 := by
    apply interchange21 q.j Qij rfl hQij
  have hEik4 : A * Xk - (Xk * A + Qik) ∈ AugPow G 4 := by
    apply interchange21 q.k Qik rfl hQik
  have hEij5 : (A * Xj - (Xj * A + Qij)) * Xk ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hEij4 hXk
  have hXjEik5 : Xj * (A * Xk - (Xk * A + Qik)) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hXj hEik4
  have hQijT7 : Qij * T ∈ AugPow G 7 := mul_mem_AugPow_all G hQij hT
  have hQijT5 : Qij * T ∈ AugPow G 5 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hQijT7
  have hXkT5 : Xk * T ∈ AugPow G 5 := mul_mem_AugPow_all G hXk hT
  have hXkQij4 : Xk * Qij ∈ AugPow G 4 := mul_mem_AugPow_all G hXk hQij
  have hXkQijT8 : Xk * Qij * T ∈ AugPow G 8 :=
    mul_mem_AugPow_all G hXkQij4 hT
  have hXkQijT5 : Xk * Qij * T ∈ AugPow G 5 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hXkQijT8
  have hEtriple5 : Qij * Xk - (Xk * Qij + T) ∈ AugPow G 5 := by
    change delta G (commR (C.x q.i ^ C.d q.i) (C.x q.j)) *
        delta G (C.x q.k) -
      (delta G (C.x q.k) *
          delta G (commR (C.x q.i ^ C.d q.i) (C.x q.j)) +
        delta G (commR (commR (C.x q.i ^ C.d q.i) (C.x q.j))
          (C.x q.k))) ∈ AugPow G 5
    exact delta_interchange_error_mem_AugPow (G := G) 5
      (commR (C.x q.i ^ C.d q.i) (C.x q.j)) (C.x q.k)
      hQijT5 hXkT5 hXkQijT5
  have htwo :
      A * Xj * Xk - (Xj * Xk * A + Xj * Qik + Xk * Qij + T) ∈
        AugPow G 5 := by
    have hsum := Submodule.add_mem (AugPow G 5)
      (Submodule.add_mem _ hEij5 hXjEik5) hEtriple5
    have heq :
        (A * Xj - (Xj * A + Qij)) * Xk +
            Xj * (A * Xk - (Xk * A + Qik)) +
            (Qij * Xk - (Xk * Qij + T)) =
          A * Xj * Xk - (Xj * Xk * A + Xj * Qik + Xk * Qij + T) := by
      noncomm_ring
    rw [← heq]
    exact hsum
  have htrunc3 :
      (C.d q.i : ℤ) • Xi + binomZ (C.d q.i) 2 • Xi ^ 2 - A ∈
        AugPow G 3 := by
    dsimp only [Xi, A]
    exact xPowerTruncation_error_mem_three C q.i
  have hbin4 :
      ((C.d q.i : ℤ) • Xi + binomZ (C.d q.i) 2 • Xi ^ 2 - A) * Xj ∈
        AugPow G 4 := mul_mem_AugPow_all G htrunc3 hXj
  have hbin5 :
      ((C.d q.i : ℤ) • Xi + binomZ (C.d q.i) 2 • Xi ^ 2 - A) * Xj * Xk ∈
        AugPow G 5 := mul_mem_AugPow_all G hbin4 hXk
  have hnormalA : A - Ysum ∈ AugPow G 3 := by
    dsimp only [A, Ysum]
    exact delta_xPower_sub_yLinear_mem_three C hclass q.i
  have hXjXk2 : Xj * Xk ∈ AugPow G 2 := mul_mem_AugPow_all G hXj hXk
  have hnormalA5 : Xj * Xk * (A - Ysum) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hXjXk2 hnormalA
  have hnormalQik : Qik - Zik ∈ AugPow G 4 := by
    dsimp only [Qik, Zik]
    exact delta_powerComm_sub_zLinear_mem_four C hclass q.i q.k
      (q.2.1.trans q.2.2)
  have hnormalQij : Qij - Zij ∈ AugPow G 4 := by
    dsimp only [Qij, Zij]
    exact delta_powerComm_sub_zLinear_mem_four C hclass q.i q.j q.2.1
  have hnormalQik5 : Xj * (Qik - Zik) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hXj hnormalQik
  have hnormalQij5 : Xk * (Qij - Zij) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hXk hnormalQij
  have htotal := Submodule.add_mem (AugPow G 5)
    (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ hbin5 htwo) hnormalA5)
      hnormalQik5) hnormalQij5
  have heq :
      (C.d q.i : ℤ) • (Xi * Xj * Xk) +
          binomZ (C.d q.i) 2 • (Xi * Xi * Xj * Xk) -
          ∑ l, C.b q.i l • (Xj * Xk * delta G (C.y l)) -
          ∑ l, C.alpha q.i q.k l • (Xj * delta G (C.z l)) -
          ∑ l, C.alpha q.i q.j l • (Xk * delta G (C.z l)) - T =
        ((C.d q.i : ℤ) • Xi + binomZ (C.d q.i) 2 • Xi ^ 2 - A) * Xj * Xk +
          (A * Xj * Xk - (Xj * Xk * A + Xj * Qik + Xk * Qij + T)) +
          Xj * Xk * (A - Ysum) + Xj * (Qik - Zik) + Xk * (Qij - Zij) := by
    dsimp only [Ysum, Zij, Zik]
    simp only [add_mul, sub_mul, mul_sub, Finset.mul_sum,
      mul_smul_comm, smul_mul_assoc, pow_two, mul_assoc]
    abel
  change (C.d q.i : ℤ) • (Xi * Xj * Xk) +
      binomZ (C.d q.i) 2 • (Xi * Xi * Xj * Xk) -
      ∑ l, C.b q.i l • (Xj * Xk * delta G (C.y l)) -
      ∑ l, C.alpha q.i q.k l • (Xj * delta G (C.z l)) -
      ∑ l, C.alpha q.i q.j l • (Xk * delta G (C.z l)) - T ∈ AugPow G 5
  rw [heq]
  exact htotal

theorem relationVII_error_mem_five (hclass : gamma G 5 = ⊥)
    (q : DoublePrimeTriple C.s) :
    (C.d q.k : ℤ) •
        (delta G (C.x q.i) * delta G (C.x q.j) * delta G (C.x q.k)) +
      binomZ (C.d q.k) 2 •
        (delta G (C.x q.i) * delta G (C.x q.j) *
          delta G (C.x q.k) * delta G (C.x q.k)) -
      ∑ l, C.b q.k l •
        (delta G (C.x q.i) * delta G (C.x q.j) * delta G (C.y l)) ∈
        AugPow G 5 := by
  let pre := delta G (C.x q.i) * delta G (C.x q.j)
  let X := delta G (C.x q.k)
  let Ysum := ∑ l, C.b q.k l • delta G (C.y l)
  have hpre : pre ∈ AugPow G 2 :=
    mul_mem_AugPow_all G (delta_mem_AugPow_one G _)
      (delta_mem_AugPow_one G _)
  have hX : X ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have htail3 := cubicBinomialTail_mem_AugPow_three (G := G)
    hX (C.d q.k) (C.d_ge_two q.k)
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.x q.k) (C.d_ge_two q.k)
  have htrunc3 :
      (C.d q.k : ℤ) • X + binomZ (C.d q.k) 2 • X ^ 2 -
          delta G (C.x q.k ^ C.d q.k) ∈ AugPow G 3 := by
    rw [hlinear]
    have heq :
        (delta G (C.x q.k ^ C.d q.k) - X ^ C.d q.k -
              higherBinomial X (C.d q.k)) +
              binomZ (C.d q.k) 2 • X ^ 2 -
            delta G (C.x q.k ^ C.d q.k) =
          -(X ^ C.d q.k + higherBinomial X (C.d q.k) -
            binomZ (C.d q.k) 2 • X ^ 2) := by
      abel
    rw [heq]
    exact Submodule.neg_mem _ htail3
  have hnormal3 : delta G (C.x q.k ^ C.d q.k) - Ysum ∈ AugPow G 3 := by
    dsimp only [Ysum]
    exact delta_xPower_sub_yLinear_mem_three C hclass q.k
  have hfirst :
      pre * ((C.d q.k : ℤ) • X + binomZ (C.d q.k) 2 • X ^ 2 -
        delta G (C.x q.k ^ C.d q.k)) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hpre htrunc3
  have hsecond : pre * (delta G (C.x q.k ^ C.d q.k) - Ysum) ∈
      AugPow G 5 := mul_mem_AugPow_all G hpre hnormal3
  have htotal := Submodule.add_mem (AugPow G 5) hfirst hsecond
  have heq :
      (C.d q.k : ℤ) • (pre * X) +
          binomZ (C.d q.k) 2 • (pre * X * X) -
          ∑ l, C.b q.k l • (pre * delta G (C.y l)) =
        pre * ((C.d q.k : ℤ) • X + binomZ (C.d q.k) 2 • X ^ 2 -
          delta G (C.x q.k ^ C.d q.k)) +
        pre * (delta G (C.x q.k ^ C.d q.k) - Ysum) := by
    dsimp only [Ysum]
    simp only [mul_add, mul_sub, Finset.mul_sum, mul_smul_comm, pow_two,
      mul_assoc]
    abel
  change (C.d q.k : ℤ) • (pre * X) +
      binomZ (C.d q.k) 2 • (pre * X * X) -
      ∑ l, C.b q.k l • (pre * delta G (C.y l)) ∈ AugPow G 5
  rw [heq]
  exact htotal

theorem relationIV_error_mem_five (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    (C.e k : ℤ) • (delta G (C.x i) * delta G (C.y k)) -
        ∑ l, C.deltaCoeff k l •
          (delta G (C.x i) * delta G (C.z l)) ∈ AugPow G 5 := by
  let X := delta G (C.x i)
  let Y := delta G (C.y k)
  let Zsum := ∑ l, C.deltaCoeff k l • delta G (C.z l)
  have hX : X ∈ AugPow G 1 := delta_mem_AugPow_one G _
  have hY : Y ∈ AugPow G 2 := delta_gamma_mem 2 (C.y_mem k)
  have hlinear := linear_delta_eq_power_delta_sub
    (G := G) (g := C.y k) (C.e_ge_two k)
  have hYpow : Y ^ C.e k ∈ AugPow G (2 * C.e k) :=
    pow_mem_AugPow G hY (C.e k)
  have hYpow4 : Y ^ C.e k ∈ AugPow G 4 :=
    AugPow_antitone_of_pos G (by omega) (by
      have he := C.e_ge_two k
      omega) hYpow
  have hhigher4 : higherBinomial Y (C.e k) ∈ AugPow G 4 :=
    higherBinomial_mem_AugPow_twice (G := G) (by omega) hY (C.e k)
  have hpowerError4 :
      (C.e k : ℤ) • Y - delta G (C.y k ^ C.e k) ∈ AugPow G 4 := by
    rw [hlinear]
    have heq :
        (delta G (C.y k ^ C.e k) - Y ^ C.e k -
            higherBinomial Y (C.e k)) - delta G (C.y k ^ C.e k) =
          -(Y ^ C.e k) - higherBinomial Y (C.e k) := by
      abel
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hYpow4) hhigher4
  have hfirst : X * ((C.e k : ℤ) • Y - delta G (C.y k ^ C.e k)) ∈
      AugPow G 5 := mul_mem_AugPow_all G hX hpowerError4
  have hstructLinear6 := delta_yStructureWord_sub_linear_mem_six C k
  have hstructLinear4 : delta G (yStructureWord C k) - Zsum ∈ AugPow G 4 :=
    AugPow_antitone_of_pos G (by omega) (by omega) hstructLinear6
  have hstruct : delta G (yStructureWord C k) ∈ AugPow G 3 := by
    apply delta_gamma_mem 3
    apply orderedProduct_mem
    intro l
    exact (gamma G 3).zpow_mem (C.z_mem l) (C.deltaCoeff k l)
  have hrem : delta G (yPowerRemainder C k : G) ∈ AugPow G 4 :=
    delta_gamma_mem 4 (yPowerRemainder C k).2
  have hcross7 :
      delta G (yStructureWord C k) * delta G (yPowerRemainder C k : G) ∈
        AugPow G 7 := mul_mem_AugPow_all G hstruct hrem
  have hcross4 :
      delta G (yStructureWord C k) * delta G (yPowerRemainder C k : G) ∈
        AugPow G 4 := AugPow_antitone_of_pos G (by omega) (by omega) hcross7
  have hnormalError4 : delta G (C.y k ^ C.e k) - Zsum ∈ AugPow G 4 := by
    rw [y_power_eq_structure_mul_remainder C hclass k, delta_mul]
    have heq :
        (delta G (yStructureWord C k) + delta G (yPowerRemainder C k : G) +
            delta G (yStructureWord C k) *
              delta G (yPowerRemainder C k : G)) - Zsum =
          (delta G (yStructureWord C k) - Zsum) +
            delta G (yPowerRemainder C k : G) +
              delta G (yStructureWord C k) *
                delta G (yPowerRemainder C k : G) := by
      abel
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.add_mem _ hstructLinear4 hrem) hcross4
  have hsecond : X * (delta G (C.y k ^ C.e k) - Zsum) ∈ AugPow G 5 :=
    mul_mem_AugPow_all G hX hnormalError4
  have htotal := Submodule.add_mem (AugPow G 5) hfirst hsecond
  have heq :
      (C.e k : ℤ) • (X * Y) -
          ∑ l, C.deltaCoeff k l • (X * delta G (C.z l)) =
        X * ((C.e k : ℤ) • Y - delta G (C.y k ^ C.e k)) +
          X * (delta G (C.y k ^ C.e k) - Zsum) := by
    dsimp only [Zsum]
    simp only [mul_sub, Finset.mul_sum, mul_smul_comm]
    abel
  change (C.e k : ℤ) • (X * Y) -
      ∑ l, C.deltaCoeff k l • (X * delta G (C.z l)) ∈ AugPow G 5
  rw [heq]
  exact htotal

@[simp]
theorem Phi_DeltaXZ (k : Fin C.t) (i : Fin C.s) :
    Phi C D (DeltaXZ C D k i) =
      ∑ l, C.deltaCoeff k l • xzImage C i l := by
  simp only [DeltaXZ, map_sum, map_zsmul, Phi_xzUnit]

@[simp]
theorem Phi_Bmixed (i j : Fin C.s) :
    Phi C D (Bmixed C D i j) =
      ∑ k, C.b i k • mixedImage C j k := by
  simp only [Bmixed, map_sum, map_zsmul, Phi_mixedUnit]

@[simp]
theorem Phi_Cxz (i j : Fin C.s) :
    Phi C D (Cxz C D i j) =
      ∑ l, C.c i l • xzImage C j l := by
  simp only [Cxz, map_sum, map_zsmul, Phi_xzUnit]

@[simp]
theorem Phi_alphaFreeZ (i j : Fin C.s) :
    Phi C D (alphaFreeZ C D i j) =
      ∑ l, C.alpha i j l • freeZImage C l := by
  simp only [alphaFreeZ, map_sum, map_zsmul, Phi_freeZUnit]

/-- G8: the coordinate representative `F_ij` maps to the retained scaled
quadratic basis vector. -/
theorem Phi_scaledQuadraticCoordinate (hclass : gamma G 5 = ⊥)
    (p : WeakPair C.s) :
    Phi C D (scaledQuadraticCoordinate C D p) =
      quotient35Of (G := G)
        ((C.d p.i : ℤ) •
          (delta G (C.x p.i) * delta G (C.x p.j)))
        (scaled_quadratic_mem_AugPow_three C p.i p.j) := by
  classical
  unfold scaledQuadraticCoordinate
  simp only [map_sub, map_add, map_zsmul, Phi_cubicUnit,
    Phi_quarticUnit, Phi_Bmixed, Phi_Cxz]
  by_cases h : p.i < p.j
  · rw [dif_pos h]
    simp only [map_add, Phi_alphaFreeZ, alphaXZ, map_sum, map_zsmul,
      Phi_xzUnit, Phi_centralElement]
    rw [centralImageHom_apply]
    unfold cubicImage quarticImage mixedImage xzImage freeZImage
    simp_rw [quotient35Of_zsmul]
    repeat' first | rw [quotient35Of_sum]
    repeat' first | rw [quotient35Of_add] | rw [quotient35Of_sub]
    apply quotient35Of_eq_of_sub_mem
    have herr := Submodule.neg_mem (AugPow G 5)
      (scaledQuadraticCoordinate_error_mem_five C hclass p)
    simpa only [dif_pos h, neg_sub, WeakTriple.i, WeakTriple.j,
      WeakTriple.k, WeakTriple.mk, WeakQuadruple.i, WeakQuadruple.j,
      WeakQuadruple.k, WeakQuadruple.l, WeakQuadruple.iiij,
      WeakQuadruple.mk, add_zero, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_neg, Submodule.coe_smul, Submodule.coe_sum] using herr
  · rw [dif_neg h, map_zero, add_zero]
    unfold cubicImage quarticImage mixedImage xzImage
    simp_rw [quotient35Of_zsmul]
    repeat' first | rw [quotient35Of_sum]
    repeat' first | rw [quotient35Of_add] | rw [quotient35Of_sub]
    apply quotient35Of_eq_of_sub_mem
    have herr := Submodule.neg_mem (AugPow G 5)
      (scaledQuadraticCoordinate_error_mem_five C hclass p)
    simpa only [dif_neg h, neg_sub, WeakTriple.i, WeakTriple.j,
      WeakTriple.k, WeakTriple.mk, WeakQuadruple.i, WeakQuadruple.j,
      WeakQuadruple.k, WeakQuadruple.l, WeakQuadruple.iiij,
      WeakQuadruple.mk, add_zero, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_neg, Submodule.coe_smul, Submodule.coe_sum] using herr

/-- G12: the fourth relation family is killed by `Phi`. -/
theorem Phi_relation_IV (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    Phi C D (relationIV C D i k) = 0 := by
  rw [relationIV, map_sub, map_zsmul, Phi_mixedUnit, Phi_DeltaXZ]
  apply sub_eq_zero.mpr
  change (C.e k : ℤ) •
      (I5InI3 G).mkQ ⟨delta G (C.x i) * delta G (C.y k), _⟩ =
    ∑ l, C.deltaCoeff k l •
      (I5InI3 G).mkQ ⟨delta G (C.x i) * delta G (C.z l), _⟩
  rw [← LinearMap.map_smul]
  simp_rw [← LinearMap.map_smul]
  rw [← map_sum, I5InI3_mkQ_eq_iff]
  simpa only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum] using
    relationIV_error_mem_five C hclass i k

@[simp]
theorem Phi_Bxxy (i : Fin C.s) (p : WeakPair C.s) :
    Phi C D (Bxxy C D i p) =
      ∑ k, C.b i k • xxyImage C p k := by
  simp only [Bxxy, map_sum, map_zsmul, Phi_xxyUnit]

@[simp]
theorem Phi_alphaXZ (i j a : Fin C.s) :
    Phi C D (alphaXZ C D i j a) =
      ∑ l, C.alpha i j l • xzImage C a l := by
  simp only [alphaXZ, map_sum, map_zsmul, Phi_xzUnit]

@[simp]
theorem Phi_Byy (i : Fin C.s) (k : Fin C.t) :
    Phi C D (Byy C D i k) =
      ∑ l, C.b i l • yyImage C (sortedWeakPair k l) := by
  simp only [Byy, map_sum, map_zsmul, Phi_yyUnit]

@[simp]
theorem Phi_centralK (i : Fin C.s) (k : Fin C.t) :
    Phi C D (centralK C D i k) =
      ∑ l, if h : k < l then
        C.b i l • centralImageHom (G := G)
          (Additive.ofMul (yyCommutator C (StrictPair.mk k l h)))
      else 0 := by
  simp only [centralK, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  split
  · simp only [map_zsmul, Phi_centralElement]
  · simp only [map_zero]

/-- G11: the third relation family is killed by `Phi`. -/
theorem Phi_relation_III (hclass : gamma G 5 = ⊥)
    (i : Fin C.s) (k : Fin C.t) :
    Phi C D (relationIII C D i k) = 0 := by
  simp only [relationIII, map_sub, map_add, map_zsmul, Phi_mixedUnit,
    Phi_xxyUnit, Phi_Byy, Phi_centralK]
  rw [sub_sub]
  apply sub_eq_zero.mpr
  change (C.d i : ℤ) •
        (I5InI3 G).mkQ ⟨delta G (C.x i) * delta G (C.y k), _⟩ +
      binomZ (C.d i) 2 •
        (I5InI3 G).mkQ
          ⟨delta G (C.x i) * delta G (C.x i) * delta G (C.y k), _⟩ =
    (∑ l, C.b i l •
      (I5InI3 G).mkQ
        ⟨delta G (C.y (sortedWeakPair k l).i) *
          delta G (C.y (sortedWeakPair k l).j), _⟩) +
    ∑ l, if h : k < l then
      C.b i l • (I5InI3 G).mkQ
        ⟨delta G (yyCommutator C (StrictPair.mk k l h) : G),
          delta_yyCommutator_mem_three C (StrictPair.mk k l h)⟩
      else 0
  rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add]
  simp_rw [← LinearMap.map_smul]
  rw [← map_sum]
  let centralSubSum : AugPow G 3 :=
    ∑ l, if h : k < l then
      C.b i l •
        (⟨delta G (yyCommutator C (StrictPair.mk k l h) : G),
          delta_yyCommutator_mem_three C (StrictPair.mk k l h)⟩ : AugPow G 3)
    else 0
  have hcentral :
      (∑ l, if h : k < l then
          (I5InI3 G).mkQ
            (C.b i l •
              (⟨delta G (yyCommutator C (StrictPair.mk k l h) : G),
                delta_yyCommutator_mem_three C (StrictPair.mk k l h)⟩ :
                AugPow G 3))
        else 0) =
      (I5InI3 G).mkQ centralSubSum := by
    dsimp only [centralSubSum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    split
    · rw [map_smul]
    · rw [map_zero]
  have hcoeCentral :
      (centralSubSum : ZG G) =
        ∑ l, if h : k < l then
          C.b i l • delta G (yyCommutator C (StrictPair.mk k l h) : G)
        else 0 := by
    dsimp only [centralSubSum]
    rw [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro l _
    split
    · rw [Submodule.coe_smul]
    · rfl
  rw [hcentral, ← map_add, I5InI3_mkQ_eq_iff]
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_sum]
  rw [hcoeCentral, sub_add_eq_sub_sub]
  exact relationIII_error_mem_five C hclass i k

/-- G10: the second relation family is killed by `Phi`. -/
theorem Phi_relation_II (hclass : gamma G 5 = ⊥)
    (p : StrictPair C.s) :
    Phi C D (relationII C D p) = 0 := by
  simp only [relationII, map_sub, map_add, map_zsmul, Phi_cubicUnit,
    Phi_quarticUnit, Phi_Bmixed, Phi_alphaFreeZ, Phi_alphaXZ, Phi_Cxz,
    Phi_centralElement]
  rw [centralImageHom_apply]
  unfold cubicImage mixedImage freeZImage quarticImage xzImage
  simp_rw [quotient35Of_zsmul]
  repeat' first | rw [quotient35Of_sum]
  repeat' first | rw [quotient35Of_add] | rw [quotient35Of_sub]
  apply quotient35Of_eq_zero_of_mem_five
  simpa only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_sum] using relationII_error_mem_five C hclass p

/-- G13: the fifth relation family is killed by `Phi`. -/
theorem Phi_relation_V (hclass : gamma G 5 = ⊥)
    (q : WeakTriple C.s) :
    Phi C D (relationV C D q) = 0 := by
  simp only [relationV, map_sub, map_add, map_zsmul, Phi_cubicUnit,
    Phi_quarticUnit, Phi_Bxxy, Phi_alphaXZ, Phi_centralElement]
  have hrearrange :
      (C.d q.i : ℤ) • cubicImage C q +
            binomZ (C.d q.i) 2 •
              quarticImage C (WeakQuadruple.iijk q.i q.j q.k q.2.1 q.2.2) -
          (∑ l, C.b q.i l •
            xxyImage C (WeakPair.mk q.j q.k q.2.2) l) -
        (∑ l, C.alpha q.i q.k l • xzImage C q.j l) -
      (∑ l, C.alpha q.i q.j l • xzImage C q.k l) -
        centralImageHom (G := G)
          (Additive.ofMul (triplePowerCommutator C q)) =
      ((C.d q.i : ℤ) • cubicImage C q +
          binomZ (C.d q.i) 2 •
            quarticImage C (WeakQuadruple.iijk q.i q.j q.k q.2.1 q.2.2)) -
        ((∑ l, C.b q.i l •
            xxyImage C (WeakPair.mk q.j q.k q.2.2) l) +
          (∑ l, C.alpha q.i q.k l • xzImage C q.j l) +
          (∑ l, C.alpha q.i q.j l • xzImage C q.k l) +
          centralImageHom (G := G)
            (Additive.ofMul (triplePowerCommutator C q))) := by
    abel
  rw [hrearrange]
  apply sub_eq_zero.mpr
  rw [centralImageHom_apply]
  change (C.d q.i : ℤ) •
        (I5InI3 G).mkQ
          ⟨delta G (C.x q.i) * delta G (C.x q.j) * delta G (C.x q.k), _⟩ +
      binomZ (C.d q.i) 2 •
        (I5InI3 G).mkQ
          ⟨delta G (C.x q.i) * delta G (C.x q.i) *
            delta G (C.x q.j) * delta G (C.x q.k), _⟩ =
    (∑ l, C.b q.i l •
      (I5InI3 G).mkQ
        ⟨delta G (C.x q.j) * delta G (C.x q.k) * delta G (C.y l), _⟩) +
    (∑ l, C.alpha q.i q.k l •
      (I5InI3 G).mkQ ⟨delta G (C.x q.j) * delta G (C.z l), _⟩) +
    (∑ l, C.alpha q.i q.j l •
      (I5InI3 G).mkQ ⟨delta G (C.x q.k) * delta G (C.z l), _⟩) +
    (I5InI3 G).mkQ
      ⟨delta G (triplePowerCommutator C q : G),
        AugPow_antitone_of_pos G (by omega) (by omega)
          (delta_gamma_mem 4 (triplePowerCommutator C q).2)⟩
  rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add]
  simp_rw [← LinearMap.map_smul]
  rw [← map_sum, ← map_sum, ← map_sum, ← map_add, ← map_add, ← map_add,
    I5InI3_mkQ_eq_iff]
  simpa only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_sum, sub_add_eq_sub_sub] using relationV_error_mem_five C hclass q

/-- G14: the sixth relation family is killed by `Phi`. -/
theorem Phi_relation_VI (hclass : gamma G 5 = ⊥)
    (q : PrimeTriple C.s) :
    Phi C D (relationVI C D q) = 0 := by
  simp only [relationVI, map_sub, map_add, map_zsmul, Phi_cubicUnit,
    Phi_quarticUnit, Phi_Bxxy, Phi_alphaXZ]
  rw [sub_sub]
  apply sub_eq_zero.mpr
  change (C.d q.j : ℤ) •
        (I5InI3 G).mkQ
          ⟨delta G (C.x q.i) * delta G (C.x q.j) * delta G (C.x q.k), _⟩ +
      binomZ (C.d q.j) 2 •
        (I5InI3 G).mkQ
          ⟨delta G (C.x q.i) * delta G (C.x q.j) *
            delta G (C.x q.j) * delta G (C.x q.k), _⟩ =
    (∑ l, C.b q.j l •
      (I5InI3 G).mkQ
        ⟨delta G (C.x q.i) * delta G (C.x q.k) * delta G (C.y l), _⟩) +
    ∑ l, C.alpha q.j q.k l •
      (I5InI3 G).mkQ ⟨delta G (C.x q.i) * delta G (C.z l), _⟩
  rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add]
  simp_rw [← LinearMap.map_smul]
  rw [← map_sum, ← map_sum, ← map_add, I5InI3_mkQ_eq_iff]
  simpa only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_sum, sub_add_eq_sub_sub] using relationVI_error_mem_five C hclass q

/-- G15: the seventh relation family is killed by `Phi`. -/
theorem Phi_relation_VII (hclass : gamma G 5 = ⊥)
    (q : DoublePrimeTriple C.s) :
    Phi C D (relationVII C D q) = 0 := by
  simp only [relationVII, map_sub, map_add, map_zsmul, Phi_cubicUnit,
    Phi_quarticUnit, Phi_Bxxy]
  apply sub_eq_zero.mpr
  change (C.d q.k : ℤ) •
        (I5InI3 G).mkQ
          ⟨delta G (C.x q.i) * delta G (C.x q.j) * delta G (C.x q.k), _⟩ +
      binomZ (C.d q.k) 2 •
        (I5InI3 G).mkQ
          ⟨delta G (C.x q.i) * delta G (C.x q.j) *
            delta G (C.x q.k) * delta G (C.x q.k), _⟩ =
    ∑ l, C.b q.k l •
      (I5InI3 G).mkQ
        ⟨delta G (C.x q.i) * delta G (C.x q.j) * delta G (C.y l), _⟩
  rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add]
  simp_rw [← LinearMap.map_smul]
  rw [← map_sum, I5InI3_mkQ_eq_iff]
  simpa only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_sum] using relationVII_error_mem_five C hclass q

/-- Every tagged defining relation is killed by `Phi`. -/
theorem Phi_relationValue (hclass : gamma G 5 = ⊥)
    (u : RelationLabel C) :
    Phi C D (relationValue C D u) = 0 := by
  rcases u with l | p | ik | ik | q | q | q
  · exact Phi_relation_I C D l
  · exact Phi_relation_II C D hclass p
  · exact Phi_relation_III C D hclass ik.1 ik.2
  · exact Phi_relation_IV C D hclass ik.1 ik.2
  · exact Phi_relation_V C D hclass q
  · exact Phi_relation_VI C D hclass q
  · exact Phi_relation_VII C D hclass q

/-- G16: the relation submodule is contained in the kernel of `Phi`. -/
theorem relationSubmodule_le_ker_Phi (hclass : gamma G 5 = ⊥) :
    relationSubmodule C D ≤ LinearMap.ker (Phi C D) := by
  rintro _ ⟨a, rfl⟩
  rw [LinearMap.mem_ker]
  change Phi C D (∑ u, a u • relationValue C D u) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro u _
  rw [map_zsmul, Phi_relationValue C D hclass u, smul_zero]

/-- G17: the coordinate map descends to the quotient by Tahara's explicit
relations. -/
noncomputable def descendedPhi (hclass : gamma G 5 = ⊥) :
    (CoordinateModule C D ⧸ relationSubmodule C D) →ₗ[ℤ]
      AugQuotient35 G :=
  (relationSubmodule C D).liftQ (Phi C D)
    (relationSubmodule_le_ker_Phi C D hclass)

@[simp]
theorem descendedPhi_mkQ (hclass : gamma G 5 = ⊥)
    (e : CoordinateModule C D) :
    descendedPhi C D hclass ((relationSubmodule C D).mkQ e) = Phi C D e := by
  rfl

end CyclicCoordinates

end Tahara
