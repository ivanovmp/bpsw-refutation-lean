import BPSW.ArcPeriod
import BPSW.ArcHarmonic
import BPSW.ArcSmooth

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcMoment


open BPSW.ArcSmooth
variable {M m : ℕ} [NeZero M] {P z : ℝ}

private theorem estimate {t : ℝ} (hm : 0 < m) (ht : |t| ≤ 2/3) :
    |t| * ArcFejer.L m t * (1 + |t| * (4*(m:ℝ))) ≤ 5 := by
  let l := ArcFejer.L m t
  have hn := ArcFejer.nonneg m t
  have hh : |t|^2 * l * (m:ℝ) ≤ 1 :=
    (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp (ArcPeriod.weighted m ht)
  have he : |t| * l ≤ 1 := by
    rcases le_total (|t| * (m:ℝ)) 1 with h|h
    · exact (mul_le_mul_of_nonneg_left (ArcFejer.le_length m t) (abs_nonneg _)).trans h
    have hu := mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg t) hn)
    unfold l at *
    nlinarith only [hu,hh]
  unfold l at *
  linarith only [hh,he]

theorem point (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P) (hz : 0 ≤ z) (hz' : z ≤ 3)
    (j : ZMod M) :
    |z - pt P j| * prob m P z j ≤
      (5*P/(M:ℝ)) * (1 / (1 + |(z/P+1/2)*(M:ℝ) - (j.val:ℝ)|)) := by
  have hP : 0 < P := by linarith
  have hpos : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  let t := (z - pt P j)/P
  have ht : t = z/P + 1/2 - j.val/(M:ℝ) := by
    unfold t pt
    field_simp
    ring
  have h1 : (j.val:ℝ)/M < 1 := (div_lt_one hpos).mpr (by exact_mod_cast j.val_lt)
  have h2 : z/P ≤ 1/6 := (div_le_iff₀ hP).mpr (by linarith)
  have h3 : |t| ≤ 2/3 := by
    rw [ht,abs_le]
    constructor <;> linarith [div_nonneg hz hP.le,div_nonneg (Nat.cast_nonneg j.val) hpos.le]
  have ha : |(z/P+1/2)*(M:ℝ) - (j.val:ℝ)| = |t| * (4*(m:ℝ)) := by
    rw [show (z/P+1/2)*(M:ℝ) - (j.val:ℝ) = t*M by
      rw [ht,sub_mul,div_mul_cancel₀ _ hpos.ne'],abs_mul,abs_of_pos hpos,
        show (M:ℝ) = 4*(m:ℝ) by exact_mod_cast hM]
  have hb : |z - pt P j| = |t| * P := by
    unfold t
    rw [abs_div,abs_of_pos hP,div_mul_cancel₀ _ hP.ne']
  rw [ha,hb,prob,L]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < 1+|t| *(4*(m:ℝ)))).mpr (estimate hm h3))
    (by positivity : 0 ≤ P/(M:ℝ)) |>.trans_eq ?_)
  · change |t| * P * (ArcFejer.L m t / _) = _
    ring
  · ring

theorem bound (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P) (hz : 0 ≤ z) (hz' : z ≤ 3) :
    (∑ j : ZMod M, |z - pt P j| * prob m P z j) ≤ 5*P/(M:ℝ) * (2*(1+Real.log M)) := by
  have hP : 0 < P := by linarith
  have hpos : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  have he : z/P < 1/2 := (div_lt_iff₀ hP).mpr (by linarith)
  have ha : (z/P+1/2)*(M:ℝ) < M := mul_lt_of_lt_one_left hpos (by linarith)
  refine (Finset.sum_le_sum (fun j _ => point hm hM hp hz hz' j)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ArcHarmonic.bound _ (by positivity) ha) (by positivity)

end BPSW.ArcMoment

#check @BPSW.ArcMoment.point
#check @BPSW.ArcMoment.bound
#print axioms BPSW.ArcMoment.point
#print axioms BPSW.ArcMoment.bound
