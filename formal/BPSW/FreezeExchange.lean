import BPSW.FreezeFixed
import BPSW.FreezeDelta
import BPSW.FreezeTriangle
import BPSW.FreezeDecay
import BPSW.TerminalEstimate

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeExchange


open BPSW.MassBox BPSW.MassData BPSW.SlotSum BPSW.SlotCut BPSW.SlotCenter
open BPSW.FreezeBound BPSW.FreezeFixed BPSW.ShiftTriangle

noncomputable def compare (s p R n : ℕ) (e : ℝ) (m : ℕ) :=
  tri (N s m) (fun i => F s m i - center s m)
    (delta (W s m) (SlotPrice.C (W s m))) (fun _ => beta (N s m) p R (W s m) n e)

variable {s n R : ℕ}

theorem height (hs : 100 ≤ s) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, 6*(n:ℝ) ≤ H (N s m) := by
  have ht : Tendsto (fun m => 2 * N s m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (TerminalEstimate.grows hs)
  exact (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp ht)).eventually (eventually_ge_atTop _)

theorem eventual (hs : 100 ≤ s) (p : ℕ) (e : ℝ) (hR : 0 < R) (hn : 1 ≤ n) :
    ∀ᶠ m : ℕ in atTop,
      |centerSum s m (shift p R (W s m) n e (SlotPrice.C (W s m))) - compare s p R n e m| ≤
        center s m / 128 := by
  have hr := (SlotCenter.positive hs).2
  have hc : 0 ≤ budget n R e := mul_nonneg
    (zero_le_one.trans (FreezeHarmonic.C_ge_one n)) (FreezeSum.positive n R e)
  have ht := FreezeDecay.decay hs (4 * ratio s * budget n R e) (by positivity)
    (1/128) (by norm_num)
  filter_upwards [ht,SlotCenter.eventual hs,SlotCut.lower hs 2,height hs n]
    with m h hcenter hw hh
  obtain ⟨hN,hc',hf⟩ := hcenter
  have hz := (SlotCenter.positive hs).1.trans_le hc'
  have hv : 0 ≤ SlotPrice.C (W s m) := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hp : 0 < H (N s m) := lt_of_lt_of_le (by positivity) hh

  rw [ShiftTriangle.identity _ _ _ _ _ hn,compare]
  have hmaj (v : ℕ) (_ : v ∈ Finset.Icc 1 (2*N s m)) :
      0 ≤ major (N s m) R (W s m) n e v := mul_nonneg
    (FreezeHarmonic.weight_nonneg hp.le _ _ _) (FreezeSum.positive _ _ _)
  refine (FreezeTriangle.difference (by omega : 0 < N s m)
    (show 0 ≤ ratio s * center s m by positivity) (show 0 ≤ 6 + SlotPrice.C (W s m) by positivity)
    (show 0 ≤ 2/H (N s m) by positivity) hf (fun y => FreezeDelta.bound _ y hv)
    hmaj (mass _ _ _ hN hh) (fun u v hu hv' hl hx =>
      (price p (W s m) n e hN hR hu hv' hl hx).2)).trans ?_
  have hlast := mul_le_mul_of_nonneg_right h hz.le
  unfold H
  refine le_trans (le_of_eq ?_) (hlast.trans_eq ?_) <;> ring

end BPSW.FreezeExchange

#check @BPSW.FreezeExchange.height
#check @BPSW.FreezeExchange.eventual
#print axioms BPSW.FreezeExchange.height
#print axioms BPSW.FreezeExchange.eventual
