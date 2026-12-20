import BPSW.MinorHitBound

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAccuracy


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative
open BPSW.MinorSlices BPSW.MinorCenter BPSW.MinorLongStrip

open BPSW.MinorPhysical BPSW.MinorZoneMask BPSW.MinorLongGrid
open BPSW.MinorPrimitiveRows BPSW.MinorRowMean

open BPSW.MinorLowerSum BPSW.MinorFrequency BPSW.MinorAgreement

theorem price (d : Data) {m : ℕ} (hm : m ≤ 2*n d.b) :
    (8+(2+24*(m:ℝ)))/res d + (2*err d+1/(res d:ℝ)*60) ≤ cost d := by
  have hK : 1 ≤ K d := Nat.one_le_iff_ne_zero.mpr (by unfold K; positivity)
  have hN : n d.b ≤ K d := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : 2048*K d ≤ 2^(5*n d.b+21) := by
    change 2^11 * 2^(4*n d.b+5) ≤ (2:ℕ)^_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (8+(2+24*(m:ℝ))) + (2*(270*((K d:ℝ)+1))+60) ≤ (2:ℝ)^(5*n d.b+21) := by
    exact_mod_cast (show (8+(2+24*m)) + (2*(270*(K d+1))+60) ≤ 2^(5*n d.b+21) by omega)
  unfold cost
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h2
    (Nat.cast_nonneg (res d))).trans_eq ?_)
  · unfold err
    ring
  · rw [res,Nat.cast_pow,Nat.cast_ofNat]

theorem estimate (d : Data) : Estimate d (kappa d.V) := by
  intro W hw hc hp f hf
  have hu := MinorHitBound.upper hw hf
  have hl := MinorLowerSum.estimate d W hw hc hp f hf
  rw [mul_assoc ((U d:ℝ)*d.V)]
  refine (abs_sub_le _ ((U d:ℝ)*d.V*prim d.V (row (support W) f) (sliced d W)) _).trans ?_
  rw [← mul_sub ((U d:ℝ)*d.V),abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ U d*(d.V:ℝ))]
  refine (add_le_add hu (mul_le_mul_of_nonneg_left hl (by positivity))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (price d hc) (by positivity)

theorem accuracy (d : Data) : MinorModel.Accuracy d :=
  ⟨kappa d.V,(kappa_bounds d.V).1,(kappa_bounds d.V).2,
    MinorDiscrepancy.accuracy (estimate d)⟩

theorem not_correct_ss (he : ∀ d, MinorModel.Energy d) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorModel.not_correct_ss accuracy he

end BPSW.MinorAccuracy

#check @BPSW.MinorAccuracy.price
#check @BPSW.MinorAccuracy.estimate
#check @BPSW.MinorAccuracy.accuracy
#check @BPSW.MinorAccuracy.not_correct_ss
#print axioms BPSW.MinorAccuracy.price
#print axioms BPSW.MinorAccuracy.estimate
#print axioms BPSW.MinorAccuracy.accuracy
#print axioms BPSW.MinorAccuracy.not_correct_ss
