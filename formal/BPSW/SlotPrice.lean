import BPSW.SlotCenter
import BPSW.SlotEuler

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotSum BPSW.MassBox BPSW.MassData BPSW.SlotCenter

namespace BPSW.SlotPrice


noncomputable def C (w : ℕ) := 1 / MassClass.V w

theorem decay {A : ℝ} (ha : 0 ≤ A) : ∀ᶠ w : ℕ in atTop, A * (C w/w) ≤ 1/64 := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hs : Tendsto (fun w : ℝ => A * (4 * (1/w + 48 * (Real.log w/w)))) atTop (nhds 0) := by
    have hh := ((tendsto_inv_atTop_zero.add (ht.const_mul 48)).const_mul 4).const_mul A
    simpa only [one_div,mul_zero,add_zero,id_eq] using hh
  filter_upwards [eventually_ge_atTop 2,
    (hs.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with w hw hh
  have he : C w / w ≤ 4 * (1/(w:ℝ) + 48 * (Real.log w/w)) := by
    refine le_trans (div_le_div_of_nonneg_right (SlotEuler.upper hw).2 (Nat.cast_nonneg w)) ?_
    exact le_of_eq (by ring)
  exact (mul_le_mul_of_nonneg_left he ha).trans (le_of_lt hh)

theorem eventual {s R : ℕ} (p n : ℕ) (e : ℝ) (hs : 100 ≤ s) (hR : 0 < R) :
    ∃ W : ℕ, ∀ᶠ m : ℕ in atTop, ∀ w : ℕ, W ≤ w →
      centerSum s m (square p R w n e (C w)) ≤ center s m/64 := by
  have hr := (SlotCenter.positive hs).2
  have ha : 0 ≤ 16 * SlotSquare.cost R n e * ratio s := by
    unfold SlotSquare.cost SlotLevel.cap
    positivity
  obtain ⟨W,hW⟩ := eventually_atTop.1 (decay ha)
  refine ⟨max W 2,?_⟩
  filter_upwards [SlotCenter.eventual hs] with m hh
  intro w hw
  obtain ⟨hw',hw⟩ := max_le_iff.mp hw
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  obtain ⟨hn,hl,hf⟩ := hh
  have hp := (SlotCenter.positive hs).1.trans_le hl
  have ht := SlotCount.sum p n e hn hw hR hc (mul_pos hr hp).le
    (fun i => F s m i - center s m) hf
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (hW w hw') hp.le]

end BPSW.SlotPrice

#check @BPSW.SlotPrice.decay
#check @BPSW.SlotPrice.eventual
#print axioms BPSW.SlotPrice.decay
#print axioms BPSW.SlotPrice.eventual
