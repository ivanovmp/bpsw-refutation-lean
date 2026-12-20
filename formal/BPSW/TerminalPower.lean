import BPSW.SlotSum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalPower


noncomputable def A (f : Weight) (x : ℕ) := ∑ i ∈ Finset.Icc 1 x, f i

variable {x : ℕ} {a b y : ℝ} {f : Weight}

theorem step (ha : 0 ≤ a) (hb : a ≤ b) (k : ℕ) :
    ((k:ℝ)+1) * (b-a)*a^k ≤ b^(k+1)-a^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := mul_le_mul_of_nonneg_right ih ha
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb (k+1)) (sub_nonneg.mpr hb)
    rw [Nat.cast_succ,pow_succ b (k+1),pow_succ a (k+1)]
    rw [pow_succ a k] at hh hu ⊢
    linarith only [hh,hu]

theorem sum (hf : ∀ i, 0 ≤ f i) (hx : A f x ≤ y) (k : ℕ) :
    ((k:ℝ)+1) * (∑ i ∈ Finset.Icc 1 x, f i*(y-A f i)^k) ≤ y^(k+1) - (y-A f x)^(k+1) := by
  induction x with
  | zero => simp [A]
  | succ x ih =>
    have he : A f (x+1) = A f x + f (x+1) := by
      unfold A
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ x+1)]
    have hl := hf (x+1)
    have h : y-A f (x+1) ≤ y-A f x := by linarith only [he,hl]
    have hh := step (sub_nonneg.mpr hx) h k
    rw [show (y-A f x)-(y-A f (x+1)) = f (x+1) by linarith only [he]] at hh
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ x+1)]
    linarith only [hh,ih (by linarith only [hx,he,hl])]

end BPSW.TerminalPower

#check @BPSW.TerminalPower.step
#check @BPSW.TerminalPower.sum
#print axioms BPSW.TerminalPower.step
#print axioms BPSW.TerminalPower.sum
