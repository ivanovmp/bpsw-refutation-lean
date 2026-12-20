import BPSW.MinorLongGrid
import BPSW.MinorRealEvent

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorLowerSum


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorCenter BPSW.MinorFrequency BPSW.MinorAxes BPSW.MinorLongGrid
open BPSW.MinorRowMean BPSW.MinorScaledRows BPSW.MinorPrimitiveRows
open BPSW.MinorVisitedPrimes

variable (d : Data) (W : Finset (Site d))
theorem exchange (e : ℕ) (B : ℕ → ℕ → ℝ) :
    mass d.V e B (sliced d W) = average (res d) (fun i =>
      mass d.V e B (fun y r => bit (allTests d W (mid (res d) i) y r))) := by
  simp only [mass,term,sliced,average,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

noncomputable def err (d : Data) : ℝ := 270*((K d:ℝ)+1)/res d

theorem bound (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) (hc : W.card ≤ 2*n d.b)
    {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime) (f : ℕ → Vec)
    (e : ℕ) (he : 0 < e) (hl : e ≤ res d) :
    |mass d.V e (row T f) (sliced d W) -
     avg (modN T) (fun s => avg (modN T) (row T f s)) * volume d W| ≤ err d := by
  have h : res d*e ≤ d.V := by
    refine (Nat.mul_le_mul_left (res d) hl).trans ?_
    rw [← sq]
    exact square d
  rw [exchange,grid_sum d W hw]
  have heq : err d = 15*(18*((K d:ℝ)+1)/res d) := by unfold err; ring
  rw [heq]
  apply approx (pos d)
  intro i
  exact MinorAxes.bound (pos d) (MinorRealEvent.limits d).2 he h (MinorRowLaw.pos ht)
    (bounds T f) (MinorRowLaw.right T f) (MinorRowLaw.left T f)
    (fun y _ _ => MinorSpatialScore.cuts d W hc (mid (res d) i) y)
    (fun r _ _ => MinorSpatialScore.short d W (mid (res d) i) r)

theorem estimate (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) (hc : W.card ≤ 2*n d.b)
    (hp : (∏ p ∈ support W,p) ≤ 2^((n d.b)^2))
    (f : ℕ → Vec) (hf : ∀ p ∈ support W, primitive (f p)) :
    |prim d.V (row (support W) f) (sliced d W) -
      kappa d.V*(volume d W*MinorAgreement.density W)| ≤ 2*err d+1/(res d:ℝ)*60 := by
  exact MinorPrimitiveRows.estimate (MinorRealEvent.limits d).2 (pos d) (support_sub d hp)
    hf (bounded d W) (volume_bound d W) (by unfold err; positivity)
    (bound d W hw hc (fun _ h => MinorVisitedPrimes.prime d.hf h) f)

end BPSW.MinorLowerSum

#check @BPSW.MinorLowerSum.exchange
#check @BPSW.MinorLowerSum.bound
#check @BPSW.MinorLowerSum.estimate
#print axioms BPSW.MinorLowerSum.exchange
#print axioms BPSW.MinorLowerSum.bound
#print axioms BPSW.MinorLowerSum.estimate
