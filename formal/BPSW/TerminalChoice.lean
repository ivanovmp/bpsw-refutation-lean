import BPSW.TerminalLevel
import BPSW.TerminalConcentration
import BPSW.TerminalConstant

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalChoice


open BPSW.SlotTelescoping BPSW.SlotValue BPSW.TerminalDistance BPSW.TerminalLevel

noncomputable def offset (p R n : ℕ) :=
  level 0 (tests p R (2^n)) n (base n)

noncomputable def cost (p R n : ℕ) (e : ℝ) : Func :=
  fun i l => |level e (tests p R i) n l|

variable {N j R : ℕ} {B : ℝ}

theorem bound (p w : ℕ) (hN : 2 ≤ N) (hR : 0 < R) (j : ℕ) :
    μ N w (j+1) (cost p R (j+1) (offset p R (j+1))) ≤
      (L R R / j) * μ N w (j+1) (TerminalDistance.dist (j+1)) := by
  rw [← TerminalMean.mul]
  refine TerminalMean.mono hN fun m hm l hl => ?_
  have h : 1 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have ht : 1 < (2:ℕ)^(j+1) := one_lt_pow₀ (by decide) (by omega)
  rw [cost,TerminalConstant.translate,offset,div_mul_eq_mul_div]
  exact TerminalLevel.uniform p 0 hR h ht hl (valid _)

theorem choose (p : ℕ) (hR : 0 < R) (hB : 0 < B) :
    ∃ n : ℕ, ∃ e : ℝ, R ≤ n ∧ ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w n (cost p R n e) ≤ B := by
  have hc := TerminalLevel.nonneg R R
  let δ := B / (L R R + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop R).and (TerminalConcentration.uniform hd)).exists
  refine ⟨j+1,offset p R (j+1),by omega,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with N hn hN
  intro w
  have hp : 0 < j := by omega
  refine (bound p w hN hR j).trans ?_
  refine (mul_le_mul_of_nonneg_left (hn w) (show 0 ≤ L R R / j by positivity)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by linarith : L R R ≤ L R R + 1) hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end BPSW.TerminalChoice

#check @BPSW.TerminalChoice.bound
#check @BPSW.TerminalChoice.choose
#print axioms BPSW.TerminalChoice.bound
#print axioms BPSW.TerminalChoice.choose
