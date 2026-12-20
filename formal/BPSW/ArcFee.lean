import BPSW.ArcClip
import BPSW.ArcDistance

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcFee


open BPSW.ArcClip
variable {Y J : ℕ} {X μ : ℝ}

noncomputable def fee (Y : ℕ) (X μ lam : ℝ) (t : ℤ) :=
  edge (gap ((t:ℝ)/Y)) + 2*μ*(rate ((t:ℝ)/Y) lam * (64 * X))

theorem nonneg (Y : ℕ) (hx : 0 ≤ X) (hm : 0 ≤ μ) (lam : ℝ) (t : ℤ) :
    0 ≤ fee Y X μ lam t :=
  add_nonneg (by unfold edge; split <;> norm_num)
    (mul_nonneg (by positivity) (mul_nonneg (rate_nonneg _ _) (by positivity)))

theorem exact_fee (hY : 0 < Y) (X μ lam : ℝ) (t : ℤ) :
    fee Y X μ lam t = (if ArcDistance.dist Y t = 0 then (1:ℝ) else 0) +
      (128*X*μ) * ((Y:ℝ)*(1/ArcDistance.dist Y t) +
        (8*|lam|)*(if |(t:ℝ)| ≤ Y then (1:ℝ) else 0)) := by
  have hp : (0:ℝ) < Y := Nat.cast_pos.mpr hY
  have he : gap ((t:ℝ)/Y) = ArcDistance.dist Y t / Y := by
    unfold gap ArcDistance.dist
    rw [abs_div,abs_of_pos hp]
    rw [show |(t:ℝ)| /(Y:ℝ)-1 = (|(t:ℝ)| -Y)/Y by field_simp,abs_div,abs_of_pos hp]
  have hz : gap ((t:ℝ)/Y) = 0 ↔ ArcDistance.dist Y t = 0 := by
    rw [he,div_eq_zero_iff]
    exact or_iff_left hp.ne'
  have hu : |(t:ℝ)/Y| ≤ 1 ↔ |(t:ℝ)| ≤ Y := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  have hr : 1/gap ((t:ℝ)/Y) = (Y:ℝ)*(1/ArcDistance.dist Y t) := by
    rw [he,one_div,inv_div,one_div,div_eq_mul_inv]
  simp only [fee,rate,band,edge,hz,hu,hr]
  ring

theorem bound (hY : 0 < Y) (hJ : Y ≤ J) (hx : 0 ≤ X) (hm : 0 ≤ μ) (lam : ℝ) :
    (∑ t ∈ Finset.Icc (-(J:ℤ)) (J:ℤ), fee Y X μ lam t) ≤
      2 + X*Y*μ * (512*(1+Real.log (J:ℝ)) + 3072*|lam|) := by
  simp only [exact_fee hY,Finset.sum_add_distrib,← Finset.mul_sum]
  have hi := ArcDistance.inside (J := J) hY
  refine (add_le_add (ArcDistance.zeros Y J)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (ArcDistance.harmonic hJ) (Nat.cast_nonneg Y))
      (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8*|lam|)))
        (by positivity : 0 ≤ 128*X*μ))).trans_eq ?_
  ring

end BPSW.ArcFee

#check @BPSW.ArcFee.nonneg
#check @BPSW.ArcFee.exact_fee
#check @BPSW.ArcFee.bound
#print axioms BPSW.ArcFee.nonneg
#print axioms BPSW.ArcFee.exact_fee
#print axioms BPSW.ArcFee.bound
