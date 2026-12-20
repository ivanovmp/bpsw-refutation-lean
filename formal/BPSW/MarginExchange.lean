import BPSW.MarginRemove
import BPSW.MarginPrice
import BPSW.FreezeExchange

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginExchange


open BPSW.FreezeBound BPSW.FreezeFixed BPSW.ShiftTriangle BPSW.MarginCut
open BPSW.MassBox BPSW.MassData BPSW.SlotCut BPSW.SlotCenter BPSW.BoxDyadic

noncomputable def kept (s p R n : ℕ) (e : ℝ) (d m : ℕ) :=
  tri (N s m) (fun i => F s m i - center s m)
    (fun u => if u ∈ lost (bits s m) (bits s m/d) then 0
      else delta (W s m) (SlotPrice.C (W s m)) u) (fun _ => beta (N s m) p R (W s m) n e)

variable {s n R : ℕ}

theorem eventual (hs : 100 ≤ s) (p n : ℕ) (e : ℝ) (hR : 0 < R) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |FreezeExchange.compare s p R n e m - kept s p R n e d m| ≤ center s m / 512 := by
  have hr := (SlotCenter.positive hs).2
  have hc : 0 ≤ budget n R e := mul_nonneg
    (zero_le_one.trans (FreezeHarmonic.C_ge_one n)) (FreezeSum.positive n R e)
  have ht := MarginPrice.small hs (12 * ratio s * budget n R e) (by positivity)
    (show (0:ℝ) < 1/512 by norm_num)
  filter_upwards [ht,eventually_ge_atTop 8] with d hd hd'
  filter_upwards [hd,MarginScales.eventual hs hd',SlotCenter.eventual hs,
    FreezeExchange.height hs n] with m he hs' hcenter hh
  obtain ⟨hN,hc',hf⟩ := hcenter
  have hz := (SlotCenter.positive hs).1.trans_le hc'
  obtain ⟨hw,ha,hk,_,_⟩ := hs'
  have hp : 0 < H (N s m) := Real.log_pos (by exact_mod_cast (show 1 < 2*N s m by omega))

  unfold FreezeExchange.compare kept
  refine (MarginRemove.estimate (by omega : 0 < N s m)
    (show 0 ≤ ratio s * center s m by positivity)
    (show 0 ≤ 6 * budget n R e / H (N s m) by positivity) hf
    (fun y hy hu => MarginBeta.initial hN hR hh hy hu p (W s m) e) _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (MarginCut.total hw ha hk) (by positivity)).trans ?_
  have hlast := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr he) hz.le
  refine le_trans (le_of_eq ?_) (hlast.trans_eq ?_) <;> ring

end BPSW.MarginExchange

#check @BPSW.MarginExchange.eventual
#print axioms BPSW.MarginExchange.eventual
