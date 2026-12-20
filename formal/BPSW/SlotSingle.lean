import BPSW.SlotAnchor
import BPSW.SlotSize

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotSingle


open BPSW.ShortTail
open BPSW.BoxDyadic (D left)

theorem eventual {s : ℕ} (hs : 100 ≤ s) (e : ℝ) :
    ∃ L W : ℕ, ∀ᶠ m : ℕ in atTop, ∀ w : ℕ, W ≤ w → w^L ≤ 2^m →
      e * centerSum s m (single w (C w)) ≤ center s m/64 := by
  let δ := 1/(512*(|e|+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (512*(|e|+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hu : δ ≤ 1/8 := by linarith only [he,mul_nonneg hd.le (abs_nonneg e)]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.exp 216/δ) (by norm_num : (1:ℝ) < 4)
  let r := k+k
  have hf : fee r ≤ δ := by
    rw [fee,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hd).mp (hk.le.trans (pow_le_pow_right₀ (by norm_num)
      (by unfold r; omega : k ≤ r)))
  obtain ⟨W,hW⟩ := eventually_atTop.1 (SlotPrice.decay (by norm_num : (0:ℝ) ≤ 1))
  refine ⟨2*r+6,max 120120 W,?_⟩
  filter_upwards [SlotSize.eventual hs hd,SlotCenter.eventual hs] with m hh hm
  obtain ⟨hl,hn,hx,ha⟩ := hh
  have hc := (SlotCenter.positive hs).1.trans_le hm.2.1
  intro w hw hz
  obtain ⟨hw,hw'⟩ := max_le_iff.mp hw
  have hp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hh : C w ≤ w := by
    have hu' := hW w hw'
    rw [one_mul,div_le_iff₀ hp] at hu'
    linarith only [hu',hp]
  have hv := (SlotEuler.upper (show 1 < w by omega)).1
  have hm' : w ≤ 2^left s m := le_trans
    (Nat.le_self_pow (by omega : 2*r+6 ≠ 0) w) (hz.trans hl)
  have ha' : 23040 * (D s m:ℝ) * (w:ℝ)^(2*r+5) ≤ δ * (N s m * V w) := by
    have he' : (w:ℝ)^(2*r+5) * w ≤ 2^m := by
      rw [← pow_succ]; exact_mod_cast hz
    rw [← mul_assoc,← div_le_iff₀ hv]
    have hb := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ (w:ℝ)^(2*r+5))) he') (by positivity : (0:ℝ) ≤ 23040 * D s m)
    unfold C at hb
    convert hb.trans ha using 1
    ring
  have hu' := SlotAnchor.bound hn hw hm' (show Even r from ⟨k,rfl⟩) hf hd hu hx ha'
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hu' (abs_nonneg e)).trans ?_
  have h : |e| * (7*δ) ≤ 1/64 := by linarith only [he,hd]
  linarith only [mul_le_mul_of_nonneg_right h hc.le]

end BPSW.SlotSingle

#check @BPSW.SlotSingle.eventual
#print axioms BPSW.SlotSingle.eventual
