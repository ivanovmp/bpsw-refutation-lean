import BPSW.MinorZoneMask
import BPSW.MinorCompareLong
import BPSW.MinorRowSum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorHitBound


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative
open BPSW.MinorSlices BPSW.MinorCenter BPSW.MinorLongStrip

open BPSW.MinorPhysical BPSW.MinorZoneMask BPSW.MinorLongGrid
open BPSW.MinorPrimitiveRows BPSW.MinorRowMean

variable {d : Data} {x : ℕ × ℕ} {W : Finset (Site d)} {f : ℕ → Vec}

theorem progression (hx : x ∈ rows d.V 1) (hw : W ⊆ base d.I d.P (width d.b+1) (Z d))
    (hf : ∀ p ∈ support W, primitive (f p)) (hc : x.1.Coprime x.2)
    (ha : MinorShift.allowed (support W) f x.1 x.2) :
    |hits d W f x - (U d:ℝ)/(x.1*modN (support W):ℕ)*
      sliced d W ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1)| ≤
      4+(2+24*(W.card:ℝ))*((U d:ℝ)/(x.1*modN (support W):ℕ)/res d) := by
  let D := MinorAllowedProgression.H (support W) f x.1 x.2
  have ht (p) (h : p ∈ support W) := MinorVisitedPrimes.prime d.hf h
  have hm := Nat.mul_pos (Nat.zero_lt_of_lt (at_row hx).1) (MinorRowLaw.pos ht)
  have h := MinorCompareLong.bound (limits d).1 hm (pos d) D
    (MinorAllowedProgression.allowed ht hf hc ha)
    W (MinorPhysical.slope d x) (offset d x) (lo d) (hi d) (gate d x)
    (fun _ _ h => slope_bound hx h.1) (fun _ h => offset_bound hx (hw h))

  have eq : hits d W f x = (((Finset.Icc (U d) (16*U d)).filter (fun i => D i ∧
      mask W (MinorPhysical.slope d x) (offset d x) (lo d) (hi d) (gate d x) ((i:ℝ)/U d))).card:ℝ) := by
    unfold hits
    apply congrArg Nat.cast
    apply congrArg Finset.card
    refine Finset.filter_congr fun i hi => and_congr_right fun hh => ?_
    exact (shifted hx (is_root hx hi hh).1 hc hw).symm
  have eq' : sliced d W ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1) =
      1/(res d:ℝ) * (((Finset.Ico (res d) (16*res d)).filter (fun i =>
        mask W (MinorPhysical.slope d x) (fun _ => 0) (lo d) (hi d) (gate d x)
          (mid (res d) i))).card:ℝ) := by
    rw [sliced,average,← Finset.sum_boole]
    refine congrArg (fun v : ℝ => 1/(res d:ℝ)*v) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [unshifted,bit]
  rw [eq,eq',← mul_assoc, mul_one_div]
  exact h

theorem per_row (hw : W ⊆ base d.I d.P (width d.b+1) (Z d))
    (hf : ∀ p ∈ support W, primitive (f p)) (x : ℕ × ℕ) (hx : x ∈ rows d.V 1) :
    |hits d W f x - (U d:ℝ)*d.V*(if x.1.Coprime x.2 then
      term d.V 1 (row (support W) f) (sliced d W) x else 0)| ≤
      4+(2+24*(W.card:ℝ))*((U d:ℝ)/x.1/res d) := by
  have ht (p) (h : p ∈ support W) := MinorVisitedPrimes.prime d.hf h
  have zero (h : ∀ i, ¬ MinorAllowedProgression.H (support W) f x.1 x.2 i) :
      hits d W f x = 0 := by simp [hits,h]
  by_cases hc : x.1.Coprime x.2
  · rw [if_pos hc]
    by_cases ha : MinorShift.allowed (support W) f x.1 x.2
    · have hs := Nat.zero_lt_of_lt (at_row hx).1
      have hv := (limits d).2
      have hp := MinorRowLaw.pos ht
      have he : (U d:ℝ)*d.V*term d.V 1 (row (support W) f) (sliced d W) x =
          (U d:ℝ)/(x.1*modN (support W):ℕ)*sliced d W ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1) := by
        rw [term,row,if_pos ha,Nat.cast_one,one_mul,Nat.cast_mul]
        field_simp
      rw [he]
      refine (progression hx hw hf hc ha).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.le_mul_of_pos_right x.1 hp)
    rw [zero (MinorAllowedProgression.not_allowed ht hf ha),term,row,if_neg ha,
      mul_zero,zero_mul,mul_zero,sub_zero,abs_zero]
    positivity
  · rw [zero (fun i h => hc ((MinorBezout.coprime_iff _ _).mpr
        ⟨i,h.choose,h.choose_spec.1⟩)),if_neg hc,mul_zero,sub_zero,abs_zero]
    positivity

theorem upper (hw : W ⊆ base d.I d.P (width d.b+1) (Z d))
    (hf : ∀ p ∈ support W, primitive (f p)) :
    |(count d W f:ℝ) - (U d:ℝ)*d.V*prim d.V (row (support W) f) (sliced d W)| ≤
      (U d:ℝ)*d.V*((8+(2+24*(W.card:ℝ)))/res d) := by
  rw [grouped,prim]
  exact MinorRowSum.bound (limits d).2 (limits d).1 (pos d) (MinorRes.long d)
    (by positivity) _ _ (per_row hw hf)

end BPSW.MinorHitBound

#check @BPSW.MinorHitBound.progression
#check @BPSW.MinorHitBound.per_row
#check @BPSW.MinorHitBound.upper
#print axioms BPSW.MinorHitBound.progression
#print axioms BPSW.MinorHitBound.per_row
#print axioms BPSW.MinorHitBound.upper
