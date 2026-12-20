import BPSW.SlotCount

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.MassBox BPSW.MassData

namespace BPSW.SlotCenter


noncomputable def lower (s : ℕ) := BoxPrime.mu s / 23040
noncomputable def ratio (s : ℕ) := capValue s / lower s + 1

variable {s : ℕ}

theorem positive (hs : 100 ≤ s) : 0 < lower s ∧ 0 < ratio s := by
  have h : 0 < lower s := div_pos (BoxPrime.mu_pos hs) (by norm_num)
  exact ⟨h,by unfold ratio capValue; positivity⟩

theorem eventual (hs : 100 ≤ s) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ N s m ∧ lower s ≤ center s m ∧
      ∀ i ∈ Finset.Ioc (N s m) (2*N s m), |F s m i - center s m| ≤ ratio s * center s m := by
  obtain ⟨T₀,hT⟩ := BoxMass.mass_lower
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop (step 0 1*17)]
    with m hT' hh
  have hm : 1 ≤ m := le_trans (by decide : 1 ≤ step 0 1 * 17) hh
  have b := MassData.bounds hs (by decide : 1 ≤ 1) (le_refl 17) hh
  have hn := b.zmin.trans b.zmax
  have hc : lower s ≤ center s m := by
    have ht : T₀ ≤ 2^left s m := (hT'.trans b.slots).trans (Nat.lt_two_pow_self.le)
    have hx : 8^m * 2^left s m ≤ 2^right s m := by
      rw [show 8 = (2:ℕ)^3 by decide,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) b.width
    exact div_le_div_of_nonneg_right (hT _ m (12*s-3) (2*s) ht hm (by omega) hx) (by norm_num)
  refine ⟨by omega,hc,fun i hi => ?_⟩
  have hpos := (positive hs).1
  have he : 1 < 2^left s m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.ne_of_gt (hm.trans b.slots))
  have hx : X s m < (2^left s m)^(4*s+1) := by
    rw [X,← pow_mul]; exact Nat.pow_lt_pow_right (by decide) b.count
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
  rw [← b.equal] at hu
  have hb : 0 ≤ F s m i ∧ F s m i ≤ capValue s := by
    rw [F]
    split
    · exact ⟨Nat.cast_nonneg _,BoxWeight.cap (fun _ hp => (Finset.mem_filter.mp hp).2)
        (fun _ hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le) he hx
        (by omega) (by omega) _⟩
    · unfold capValue; exact ⟨le_rfl,by positivity⟩
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ capValue s / lower s by unfold capValue; positivity)
  rw [div_mul_cancel₀ _ hpos.ne'] at hh
  rw [ratio,add_mul,one_mul,abs_le]
  constructor <;> linarith only [hh,hb.1,hb.2,hpos,hc]

end BPSW.SlotCenter

#check @BPSW.SlotCenter.positive
#check @BPSW.SlotCenter.eventual
#print axioms BPSW.SlotCenter.positive
#print axioms BPSW.SlotCenter.eventual
