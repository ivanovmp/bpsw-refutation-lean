import BPSW.MarginCut
import BPSW.MarginScales

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginPrice


open BPSW.BoxDyadic BPSW.SlotCut BPSW.FreezeBound BPSW.MassData BPSW.MarginCut

variable {s : ℕ}

theorem height (hs : 100 ≤ s) : ∀ᶠ m : ℕ in atTop,
    H (N s m) = (bits s m:ℝ) * Real.log 2 := by
  filter_upwards [eventually_ge_atTop (step 0 1 * 17)] with m hm
  have he := (MassData.bounds hs (by decide : 1 ≤ 1) (le_refl 17) hm).equal
  rw [H,← he,X,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

theorem small (hs : 100 ≤ s) (A : ℝ) (ha : 0 ≤ A) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      A * fee (index s m) (bits s m/d) ≤ δ * H (N s m) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < δ/2 * Real.log 2 := by positivity
  obtain ⟨d₀,hd₀⟩ := exists_nat_gt (A*72/(δ/2 * Real.log 2))
  filter_upwards [eventually_ge_atTop d₀] with d hd'
  have hD : A*72 ≤ d * (δ/2 * Real.log 2) :=
    (div_le_iff₀ hc).mp (hd₀.le.trans (Nat.cast_le.mpr hd'))
  filter_upwards [MarginScales.decay hs (A*200018) (by positivity) (δ/2)
    (by positivity),height hs] with m he ht
  have hb : (↑(bits s m/d:ℕ):ℝ) * d ≤ (bits s m:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (bits s m) d
  have h1 := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) (bits s m/d))
  have h2 := mul_le_mul_of_nonneg_right hb hc.le
  have h3 : A*72*↑(bits s m/d:ℕ) ≤ δ/2*H (N s m) := by
    rw [ht]
    linarith only [h1,h2]
  change A * 200018 * (↑(index s m+1:ℕ):ℝ)^2 ≤ δ/2 * H (N s m) at he
  rw [Nat.cast_add,Nat.cast_one] at he
  unfold fee
  have hp := mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (index s m))
  have hq := mul_nonneg ha (sq_nonneg (index s m:ℝ))
  linarith only [h3,he,hp,hq]

end BPSW.MarginPrice

#check @BPSW.MarginPrice.height
#check @BPSW.MarginPrice.small
#print axioms BPSW.MarginPrice.height
#print axioms BPSW.MarginPrice.small
