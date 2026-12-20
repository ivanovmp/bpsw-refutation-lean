import BPSW.StairTriangle
import BPSW.StairScale
import BPSW.MarginExchange

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairExchange


open BPSW.MassBox BPSW.MassData BPSW.SlotCut BPSW.SlotCenter BPSW.BoxDyadic
open BPSW.ShiftTriangle BPSW.StairTriangle

def q (b : ℕ) := 2*Nat.log 2 b+2

noncomputable def value (s p R n : ℕ) (e : ℝ) (d m : ℕ) :=
  stair (N s m) (bits s m) (bits s m/d) (2^q (bits s m))
    (term (fun i => F s m i - center s m) (delta (W s m) (SlotPrice.C (W s m)))
      (FreezeFixed.beta (N s m) p R (W s m) n e))

variable {s d R : ℕ}

theorem grows (hs : 100 ≤ s) : Tendsto (bits s) atTop atTop := by
  have hh : 0 < s := by omega
  exact tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m
    (by positivity : 0 < 24*s*s)) tendsto_id

theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (p n : ℕ) (e : ℝ) (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      |MarginExchange.kept s p R n e d m - value s p R n e d m| ≤ center s m / 512 := by
  let B := (n:ℝ) * FreezeSum.C n R e
  have hb : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (FreezeSum.positive _ _ _)
  have hr := (SlotCenter.positive hs).2
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt (512*72*ratio s*B)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (grows hs).eventually (StairScale.eventual hd),
    (grows hs).eventually (eventually_ge_atTop b₀)] with m h hs' hsc ht
  obtain ⟨hN,hc,hf⟩ := h
  have hz := (SlotCenter.positive hs).1.trans_le hc
  obtain ⟨hw,ha,hk,h1,h2⟩ := hs'
  obtain ⟨hq,hQ,_,_⟩ := hsc h1 h2
  let D := delta (W s m) (SlotPrice.C (W s m))
  let G (i : ℕ) := F s m i - center s m
  let β := FreezeFixed.beta (N s m) p R (W s m) n e
  have hd' (y : ℕ) (hy : 2^(bits s m/d) ≤ y) : ∑ u ∈ Finset.Icc 1 y, |D u| ≤ 9 * y :=
    MarginSieve.bound hw (by rw [W,← pow_mul,mul_comm]; exact
      (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans hy)

  have he (u v : ℕ) (hu : 0 < u) (hv : v ∈ Finset.Ioc (N s m/u) (2*N s m/u)) :
      |term G D β u v| ≤ ratio s * center s m * B * |D u| := by
    obtain ⟨hl,hu'⟩ := Finset.mem_Ioc.mp hv
    have hl' : 0 < v := (Nat.zero_le _).trans_lt hl
    have hv' := Finset.mem_Icc.mpr (show 1 ≤ v ∧ v ≤ 2*N s m from
      ⟨hl',hu'.trans (Nat.div_le_self _ _)⟩)
    have hG : |G (u*v)| ≤ ratio s * center s m := by
      refine hf _ (Finset.mem_Ioc.mpr ?_)
      rw [mul_comm]
      exact ⟨(Nat.div_lt_iff_lt_mul hu).mp hl,(Nat.le_div_iff_mul_le hu).mp hu'⟩
    rw [term,abs_mul,abs_mul,mul_right_comm (ratio s * center s m)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hG (abs_nonneg _))
      (MarginBeta.bounded hN hR hv' p (W s m) n e) (abs_nonneg _) (by positivity)
  have hu : 512*72*ratio s*B ≤ (bits s m:ℝ) := hb₀.le.trans (Nat.cast_le.mpr ht)
  refine (StairTriangle.price (N := N s m) rfl hk hq (by positivity) he hd').trans ?_
  have hQ' : (bits s m:ℝ)^2 ≤ (↑(2^q (bits s m):ℕ):ℝ) := by exact_mod_cast hQ
  apply (div_le_iff₀ (by positivity)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ' (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ center s m * bits s m by positivity)]

end BPSW.StairExchange

#check @BPSW.StairExchange.grows
#check @BPSW.StairExchange.eventual
#print axioms BPSW.StairExchange.grows
#print axioms BPSW.StairExchange.eventual
