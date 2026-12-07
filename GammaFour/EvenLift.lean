import GammaFour.ParityCorrection
import GammaFour.ParityElimination

namespace GammaFour

variable {s t : ℕ} {d : Fin s → ℤ} {e : Fin t → ℤ}
  {b : Matrix (Fin s) (Fin t) ℤ} {N : Matrix (Fin s) (Fin s) ℤ}

/-- Distinct primary orders differ by an even integral factor. -/
def EvenOrderRatios (d : Fin s → ℤ) : Prop :=
  ∀ i j, d i ≠ d j →
    (∃ q, d i = d j * q ∧ 2 ∣ q) ∨ (∃ q, d j = d i * q ∧ 2 ∣ q)

theorem AdmissibleVector.correction_even_off_block
    (hd : ∀ i, d i ≠ 0) (hr : EvenOrderRatios d) (p : Fin s)
    (v : AdmissibleVector d e b (d p)) (i j : Fin s)
    (hij : d i = d j) (hip : d i ≠ d p) : 2 ∣ v.correction i j := by
  rcases hr i p hip with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
  · exact v.correction_on_larger_block_even (hd p) i j (hij.symm.trans hq) he
  · have hn : q ∣ v.n i := by
      obtain ⟨k, hk⟩ := v.integral i
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ (hd i)
      calc
        d i * v.n i = d p * k := hk
        _ = d i * (q * k) := by rw [hq, mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_trans he hn) _

def AdmissibleVector.rebase {D E : ℤ} (v : AdmissibleVector d e b D)
    (h : D = E) : AdmissibleVector d e b E where
  n := v.n
  zeta := v.zeta
  integral j := h ▸ v.integral j
  column k := h ▸ v.column k

/-- Eliminate one entire equal-order block, preserving every other even block. -/
theorem eliminate_order_block
    (hd : ∀ i, d i ≠ 0) (hr : EvenOrderRatios d)
    (hN : ∀ i j, d j ∣ N i j)
    (hsym : ∀ i j, d i = d j → 2 * d i ∣ N i j)
    (W : LiftWitness d e b N) (p : Fin s) :
    ∃ W' : LiftWitness d e b N,
      (∀ i j, d i = d p → d j = d p → 2 ∣ W'.a i j) ∧
      (∀ i j, d i = d j → d i ≠ d p → 2 ∣ W.a i j → 2 ∣ W'.a i j) := by
  classical
  let X := {V : LiftWitness d e b N //
    ∀ i j, d i = d j → d i ≠ d p → 2 ∣ W.a i j → 2 ∣ V.a i j}
  let I := {i : Fin s // d i = d p}
  let S : X → Matrix I I (ZMod 2) := fun V i j => (V.val.a i.val j.val : ZMod 2)
  have keep (V : X) (v : AdmissibleVector d e b (d p)) :
      ∃ V' : X, V'.val = v.correct (hd p) V.val := by
    refine ⟨⟨v.correct (hd p) V.val, ?_⟩, rfl⟩
    intro i j hij hip hw
    exact dvd_sub (V.property i j hij hip hw)
      (v.correction_even_off_block hd hr p i j hij hip)
  have symm (V : X) (i j : I) : S V i j = S V j i := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    exact equal_order_block_symmetric V.val i.val j.val (hd i.val)
      (i.property.trans j.property.symm) (hsym _ _ (i.property.trans j.property.symm))
  have diag (V : X) (q : I) (_ : S V q q = 1) :
      ∃ V' : X, ∀ i j, S V' i j = S V i j - S V i q * S V j q := by
    let v : AdmissibleVector d e b (d p) :=
      (columnAdmissible V.val q.val (fun i => hN i q.val)).rebase q.property
    obtain ⟨V', hv⟩ := keep V v
    refine ⟨V', ?_⟩
    intro i j
    change (V'.val.a i.val j.val : ZMod 2) = _
    rw [hv]
    change ((V.val.a i.val j.val - v.correction i.val j.val : ℤ) : ZMod 2) = _
    rw [v.correction_on_current_block (hd p) _ _ j.property]
    have vi (i : I) : v.n i.val = V.val.a i.val q.val := by rfl
    simp only [Int.cast_sub, Int.cast_mul, vi]
    rfl
  have off (V : X) (q r : I) (_ : S V q q = 0) (_ : S V r r = 0)
      (_ : S V q r = 1) : ∃ V' : X, ∀ i j,
      S V' i j = S V i j - (S V i q * S V j r + S V i r * S V j q) := by
    let v : AdmissibleVector d e b (d p) :=
      (columnAdmissible V.val q.val (fun i => hN i q.val)).rebase q.property
    let w : AdmissibleVector d e b (d p) :=
      (columnAdmissible V.val r.val (fun i => hN i r.val)).rebase r.property
    obtain ⟨V₁, h₁⟩ := keep V v
    obtain ⟨V₂, h₂⟩ := keep V₁ w
    obtain ⟨V₃, h₃⟩ := keep V₂ (v.add w)
    refine ⟨V₃, ?_⟩
    intro i j
    have hh : V₃.val = v.correctThree w (hd p) V.val := by rw [h₃, h₂, h₁]; rfl
    have vi (i : I) : v.n i.val = V.val.a i.val q.val := by rfl
    have wi (i : I) : w.n i.val = V.val.a i.val r.val := by rfl
    have hcast := (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
      (v.three_corrections_polarize w (hd p) V.val i.val j.val j.property)
    change (V₃.val.a i.val j.val : ZMod 2) = _
    rw [hh]
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, vi, wi] using hcast
  obtain ⟨V, hV⟩ := symmetric_elimination S symm diag off
    (⟨W, by intros; assumption⟩ : X)
  refine ⟨V.val, ?_, V.property⟩
  intro i j hi hj
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hV ⟨i, hi⟩ ⟨j, hj⟩)

/-- The complete parity normalization, with both lift equations retained. -/
theorem evenLiftWitness_exists
    (hd : ∀ i, d i ≠ 0) (hr : EvenOrderRatios d)
    (hN : ∀ i j, d j ∣ N i j)
    (hsym : ∀ i j, d i = d j → 2 * d i ∣ N i j)
    (W : LiftWitness d e b N) : ∃ W' : LiftWitness d e b N, W'.EvenBlocks := by
  classical
  have normalize (A : Finset (Fin s)) :
      ∃ V : LiftWitness d e b N, ∀ i ∈ A, ∀ j, d i = d j → 2 ∣ V.a i j := by
    induction A using Finset.induction_on with
    | empty => exact ⟨W, by simp⟩
    | @insert p A hp ih =>
      obtain ⟨V, hV⟩ := ih
      obtain ⟨V', hnew, hkeep⟩ := eliminate_order_block hd hr hN hsym V p
      refine ⟨V', ?_⟩
      intro i hi j hij
      by_cases hip : d i = d p
      · exact hnew i j hip (hij.symm.trans hip)
      · have hiA : i ∈ A := by
          rcases Finset.mem_insert.mp hi with rfl | h
          · exact (hip rfl).elim
          · exact h
        exact hkeep i j hij hip (hV i hiA j hij)
  obtain ⟨V, hV⟩ := normalize Finset.univ
  exact ⟨V, fun i j h => hV i (Finset.mem_univ i) j h⟩

end GammaFour
