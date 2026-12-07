import GammaFour.LiftWitness
import Mathlib.Tactic

namespace GammaFour

variable {s t : ℕ} {d : Fin s → ℤ} {e : Fin t → ℤ}
  {b : Matrix (Fin s) (Fin t) ℤ} {N : Matrix (Fin s) (Fin s) ℤ}

/-- An integral admissible vector in the form used by the correction.
The first field explicitly asserts divisibility of the entire numerator. -/
structure AdmissibleVector (d : Fin s → ℤ) (e : Fin t → ℤ)
    (b : Matrix (Fin s) (Fin t) ℤ) (D : ℤ) where
  n : Fin s → ℤ
  zeta : Fin t → ℤ
  integral : ∀ j, D ∣ d j * n j
  column : ∀ k, Int.ModEq (e k) (∑ i, b i k * n i) (D * zeta k)

namespace AdmissibleVector
variable {D : ℤ}

def add (v w : AdmissibleVector d e b D) : AdmissibleVector d e b D where
  n i := v.n i + w.n i
  zeta k := v.zeta k + w.zeta k
  integral j := by
    rw [mul_add]
    exact dvd_add (v.integral j) (w.integral j)
  column k := by
    simpa only [mul_add, Finset.sum_add_distrib] using (v.column k).add (w.column k)

def scaled (v : AdmissibleVector d e b D) (j : Fin s) : ℤ := d j * v.n j / D

theorem scaled_exact (v : AdmissibleVector d e b D) (j : Fin s) :
    D * v.scaled j = d j * v.n j := Int.mul_ediv_cancel' (v.integral j)

def correction (v : AdmissibleVector d e b D) (i j : Fin s) : ℤ :=
  v.n i * v.scaled j

theorem correction_weighted_symmetric (v : AdmissibleVector d e b D) (hD : D ≠ 0)
    (i j : Fin s) : d i * v.correction i j = d j * v.correction j i := by
  apply mul_left_cancel₀ hD
  dsimp [correction]
  calc
    D * (d i * (v.n i * v.scaled j)) = (d i * v.n i) * (D * v.scaled j) := by ring
    _ = (D * v.scaled i) * (d j * v.n j) := by rw [v.scaled_exact, v.scaled_exact]
    _ = D * (d j * (v.n j * v.scaled i)) := by ring

/-- One correction preserves both exact pair equations and column congruences. -/
def correct (v : AdmissibleVector d e b D) (hD : D ≠ 0)
    (W : LiftWitness d e b N) : LiftWitness d e b N where
  a i j := W.a i j - v.correction i j
  chi j k := W.chi j k - v.n j * v.zeta k
  pair i j := by
    have h := W.pair i j
    have hc := v.correction_weighted_symmetric hD i j
    dsimp at *
    linarith
  column j k := by
    have h := (W.column j k).sub ((v.column k).mul_left (v.scaled j))
    have hl : (∑ i, b i k * (W.a i j - v.correction i j)) =
        (∑ i, b i k * W.a i j) - v.scaled j * ∑ i, b i k * v.n i := by
      simp only [correction, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hr : d j * (W.chi j k - v.n j * v.zeta k) =
        d j * W.chi j k - v.scaled j * (D * v.zeta k) := by
      have hs := v.scaled_exact j
      nlinarith [congrArg (fun z : ℤ => z * v.zeta k) hs]
    rw [hl, hr]
    exact h

theorem correction_on_current_block (v : AdmissibleVector d e b D) (hD : D ≠ 0)
    (i j : Fin s) (hj : d j = D) : v.correction i j = v.n i * v.n j := by
  have hs : v.scaled j = v.n j := by
    apply mul_left_cancel₀ hD
    rw [v.scaled_exact, hj]
  simp [correction, hs]

theorem correction_on_larger_block_even (v : AdmissibleVector d e b D) (hD : D ≠ 0)
    (i j : Fin s) {q : ℤ} (hj : d j = D * q) (hq : 2 ∣ q) :
    2 ∣ v.correction i j := by
  have hs : v.scaled j = q * v.n j := by
    apply mul_left_cancel₀ hD
    rw [v.scaled_exact, hj, mul_assoc]
  dsimp [correction]
  rw [hs]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq _) _

theorem correction_on_smaller_block_even (v : AdmissibleVector d e b D) (hD : D ≠ 0)
    (i j : Fin s) {q vi vj : ℤ} (hj : D = d j * q) (hq : 2 ∣ q)
    (hi : v.n i = q * vi) (hnj : v.n j = q * vj) :
    2 ∣ v.correction i j := by
  have hs : v.scaled j = vj := by
    apply mul_left_cancel₀ hD
    rw [v.scaled_exact, hnj, ← mul_assoc, ← hj]
  dsimp [correction]
  rw [hi, hs]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq _) _

/-- The three vectors are fixed before the first correction; all three
intermediate states retain both lift equations by their type. -/
def correctThree (v w : AdmissibleVector d e b D) (hD : D ≠ 0)
    (W : LiftWitness d e b N) : LiftWitness d e b N :=
  (v.add w).correct hD (w.correct hD (v.correct hD W))

theorem three_corrections_polarize (v w : AdmissibleVector d e b D) (hD : D ≠ 0)
    (W : LiftWitness d e b N) (i j : Fin s) (hj : d j = D) :
    Int.ModEq 2 ((v.correctThree w hD W).a i j)
      (W.a i j - (v.n i * w.n j + w.n i * v.n j)) := by
  change Int.ModEq 2
    (W.a i j - v.correction i j - w.correction i j - (v.add w).correction i j) _
  rw [v.correction_on_current_block hD i j hj,
    w.correction_on_current_block hD i j hj,
    (v.add w).correction_on_current_block hD i j hj]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨v.n i * v.n j + w.n i * w.n j, ?_⟩
  dsimp [add]
  ring

end AdmissibleVector

/-- Every current column is admissible once the corresponding column of N
is divisible by its order. This is preserved as the witness changes. -/
def columnAdmissible (W : LiftWitness d e b N) (p : Fin s)
    (hN : ∀ i, d p ∣ N i p) : AdmissibleVector d e b (d p) where
  n i := W.a i p
  zeta k := W.chi p k
  integral i := by
    have h := dvd_add (hN i) (dvd_mul_right (d p) (W.a p i))
    have heq : N i p + d p * W.a p i = d i * W.a i p := by
      linear_combination -(W.pair i p)
    rwa [heq] at h
  column k := W.column p k

theorem equal_order_block_symmetric (W : LiftWitness d e b N)
    (i j : Fin s) (hd : d i ≠ 0) (hij : d i = d j) (hN : 2 * d i ∣ N i j) :
    Int.ModEq 2 (W.a i j) (W.a j i) := by
  obtain ⟨k, hk⟩ := hN
  have hpair := W.pair i j
  rw [← hij, hk] at hpair
  have hdiff : W.a j i - W.a i j = 2 * (-k) := by
    apply mul_left_cancel₀ hd
    linear_combination -hpair
  exact Int.modEq_iff_dvd.mpr ⟨-k, hdiff⟩

theorem diagonal_step_kills_column (W : LiftWitness d e b N) (p : Fin s)
    (hD : d p ≠ 0) (hN : ∀ i, d p ∣ N i p)
    (hpp : Int.ModEq 2 (W.a p p) 1) (i : Fin s) :
    Int.ModEq 2 (((columnAdmissible W p hN).correct hD W).a i p) 0 := by
  let v := columnAdmissible W p hN
  change Int.ModEq 2 (W.a i p - v.correction i p) 0
  rw [v.correction_on_current_block hD i p rfl]
  change Int.ModEq 2 (W.a i p - W.a i p * W.a p p) 0
  simpa using (Int.ModEq.refl (W.a i p)).sub (hpp.mul_left (W.a i p))

end GammaFour
