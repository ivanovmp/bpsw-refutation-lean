import BPSW.MinorCenter
import BPSW.MinorFrequency

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorLongGrid


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorCenter BPSW.MinorFrequency BPSW.MinorAxes

def indices (R : ℕ) := Finset.Ico R (16*R)
noncomputable def average (R : ℕ) (f : ℕ → ℝ) := 1/(R:ℝ)*∑ i ∈ indices R, f i

theorem size (R : ℕ) : ((indices R).card:ℝ) = 15*R := by
  rw [indices,Nat.card_Ico,show 16*R-R=15*R by omega]
  push_cast
  rfl

theorem approx {R : ℕ} (hr : 0 < R) {f g : ℕ → ℝ} {b e : ℝ}
    (h : ∀ i, |f i - b*g i| ≤ e) :
    |average R f - b*average R g| ≤ 15*e := by
  unfold average
  rw [mul_left_comm b,Finset.mul_sum _ _ b,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/R)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => h i)) (by positivity : (0:ℝ) ≤ 1/R)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,size]
  field_simp

variable (d : Data) (W : Finset (Site d))

noncomputable def sliced (y r : ℝ) :=
  average (res d) fun i => bit (allTests d W (mid (res d) i) y r)

theorem bounded (y r : ℝ) : |sliced d W y r| ≤ 15 := by
  have h := approx (pos d) (f:=fun i => bit (allTests d W (mid (res d) i) y r))
    (g:=fun _ => 0) (b:=0) (e:=1) (fun i => by unfold bit; split <;> norm_num)
  simpa only [sliced,zero_mul,sub_zero,mul_one] using h

theorem grid_sum (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) :
    volume d W = average (res d) (fun i => vol (res d) (allTests d W (mid (res d) i))) := by
  have h : ((grids d W).card:ℝ) = ∑ t ∈ grid (res d),
      bit (allTests d W (mid (res d) t.1) (mid (res d) t.2.1) (mid (res d) t.2.2)) := by
    rw [grids,← Finset.sum_boole]
    exact Finset.sum_congr rfl fun t ht => by simp only [on_grid ht hw,bit]
  rw [volume,h,grid,Finset.sum_product]
  simp only [Finset.sum_product,average,indices,vol,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by ring

theorem volume_bound : |volume d W| ≤ 15 := by
  have hr := pos d
  rw [volume,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),← MinorMidpoint.card]
  exact_mod_cast Finset.card_filter_le _ _

end BPSW.MinorLongGrid

#check @BPSW.MinorLongGrid.size
#check @BPSW.MinorLongGrid.approx
#check @BPSW.MinorLongGrid.bounded
#check @BPSW.MinorLongGrid.grid_sum
#check @BPSW.MinorLongGrid.volume_bound
#print axioms BPSW.MinorLongGrid.size
#print axioms BPSW.MinorLongGrid.approx
#print axioms BPSW.MinorLongGrid.bounded
#print axioms BPSW.MinorLongGrid.grid_sum
#print axioms BPSW.MinorLongGrid.volume_bound
