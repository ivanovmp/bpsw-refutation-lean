import BPSW.CutoffModulus
import BPSW.CutoffStep

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.CutoffFiber BPSW.CutoffMarkov BPSW.CutoffModulus BPSW.CutoffStep

namespace BPSW.CutoffRec

def level (b R j : ℕ) := b*R^j

variable {b R j k D A E L : ℕ}

theorem mono (hr : 0 < R) (h : j ≤ k) : level b R j ≤ level b R k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr h)

theorem base (hr : 0 < R) (j : ℕ) : b ≤ level b R j := by
  simpa [level] using mono (b := b) hr (Nat.zero_le j)

theorem next_level (b R j : ℕ) : level b R (j+1) = level b R j * R := by
  rw [level,level,pow_succ,mul_assoc]

variable [NeZero L]

noncomputable def left (D L E b R A : ℕ) [NeZero L] : ℕ → Finset (Grid D L)
  | 0 => Finset.univ
  | j+1 => (left D L E b R A j).filter fun x =>
    ¬ cheap A (modulus E (level b R (j+1))) (level b R (j+1)) x

theorem mem_left {x : Grid D L} :
    x ∈ left D L E b R A j ↔
      ∀ k < j, ¬cheap A (modulus E (level b R (k+1))) (level b R (k+1)) x := by
  induction j with
  | zero => simp [left]
  | succ j ih =>
    rw [left,Finset.mem_filter,ih,Nat.forall_lt_succ_right]

theorem invariant (hr : 0 < R) :
    Stable (modulus E (level b R j)) (left D L E b R A j) := by
  intro i x hx y hy he
  rw [mem_left] at hx ⊢
  intro k hk h
  have hd := divides E (mono (b := b) hr (show k+1 ≤ j from hk))
  apply hx k hk
  unfold cheap at h
  rw [cost_eq hy (fun m hm => he m (hm.trans hd))] at h
  exact h

theorem estimate (hl : 1 < L) (hb : 2 ≤ b) (hr : 0 < R) (he : 0 < E)
    {τ : ℝ} (ht : 0 ≤ τ) (hs : 96 * (A:ℝ) * D ≤ τ * R)
    (hd : modulus E (level b R j) ∣ L) :
    ((left D L E b R A j).card:ℝ) ≤
      Fintype.card (Grid D L) * (τ + (1 - gain D R)^j) := by
  induction j with
  | zero =>
    rw [left,Finset.card_univ,pow_zero]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  | succ j ih =>
    let n := level b R j
    have hn : 2 ≤ n := hb.trans (base hr j)
    have hu : n ≤ n*R := Nat.le_mul_of_pos_right _ hr
    rw [next_level,split E hu] at hd
    rw [left,next_level,split E hu]
    have h := step hl (block n (n*R)) hd he (factors he) at_block hn hr hs
      (invariant (D := D) (A := A) (L := L) (j := j) hr)
    have hprev := ih ((dvd_mul_right _ _).trans hd)
    refine h.trans ?_
    have ht' := mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr (gain_le D R))
    rw [pow_succ]
    linarith only [ht']

end BPSW.CutoffRec

#check @BPSW.CutoffRec.mono
#check @BPSW.CutoffRec.base
#check @BPSW.CutoffRec.next_level
#check @BPSW.CutoffRec.mem_left
#check @BPSW.CutoffRec.invariant
#check @BPSW.CutoffRec.estimate
#print axioms BPSW.CutoffRec.mono
#print axioms BPSW.CutoffRec.base
#print axioms BPSW.CutoffRec.next_level
#print axioms BPSW.CutoffRec.mem_left
#print axioms BPSW.CutoffRec.invariant
#print axioms BPSW.CutoffRec.estimate
