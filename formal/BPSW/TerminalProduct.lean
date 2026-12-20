import BPSW.TerminalPower

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalProduct


open BPSW.TerminalPower

noncomputable def H (f : Weight) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, x => ∑ i ∈ Finset.Icc 1 x, f i * H f k (x/i)

variable {x : ℕ} {f : Weight}

theorem upper (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, 1 ≤ i → A f i ≤ Real.log i + 6)
    (hx : 1 ≤ x) (k : ℕ) :
    (k.factorial:ℝ) * H f k x ≤ (Real.log x + 6*k)^k := by
  induction k generalizing x with
  | zero => simp [H]
  | succ k ih =>
    let y := Real.log x + 6*((k:ℝ)+1)
    have hy : A f x ≤ y := by unfold y; linarith [ha x hx,Nat.cast_nonneg (α := ℝ) k]
    have hu (i : ℕ) (hi : i ∈ Finset.Icc 1 x) :
        (k.factorial:ℝ) * H f k (x/i) ≤ (y-A f i)^k := by
      obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hi
      have hd : 1 ≤ x/i := (Nat.le_div_iff_mul_le hl).mpr (by simpa using hh)
      have he := Real.log_le_log (by positivity : 0 < (↑(x/i:ℕ):ℝ))
        (Nat.cast_div_le (α := ℝ))
      rw [Real.log_div (by positivity) (by positivity)] at he
      refine (ih hd).trans (pow_le_pow_left₀
        (add_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (by positivity)) ?_ k)
      unfold y
      linarith only [he,ha i hl]
    rw [H,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc,Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi => ?_))
      (show 0 ≤ (k:ℝ)+1 by positivity))
      ((TerminalPower.sum hf hy k).trans (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hy) _)))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hu i hi) (hf i)

end BPSW.TerminalProduct

#check @BPSW.TerminalProduct.upper
#print axioms BPSW.TerminalProduct.upper
