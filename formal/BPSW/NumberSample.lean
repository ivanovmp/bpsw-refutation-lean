import BPSW.NumberOverlap
import BPSW.NumberRisk

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor

namespace BPSW.NumberSample

open BPSW.NumberOverlap BPSW.NumberRisk

variable {s d r m F R : ℕ}

def size (s F m : ℕ) := F*(bits s m+1)^7*W s m^800

theorem growth (p : Parameters s d) (hf : 0 < F) (R : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      W s m^800 ≤ size s F m ∧ size s F m ≤ W s m^801 ∧
      10*(width d+1)*amp (width d) ≤ W s m ∧
      10*payment s d R m*(2*bits s m:ℝ)^4 ≤ W s m ∧
      (2*bits s m:ℝ)^2 ≤ W s m := by
  filter_upwards [NumberFloor.growth p (F*128) 7,
    NumberFloor.growth p (↑(10*(width d+1)*amp (width d):ℕ):ℝ) 0,
    NumberFloor.growth p (640*factor d R) 6,
    NumberFloor.growth p 4 2,eventually_ge_atTop 1] with m ha hb hc he hm
  have hh := (initial p hm).2.1
  have ht : F*(bits s m+1)^7 ≤ W s m := by
    refine (Nat.mul_le_mul_left F (Nat.pow_le_pow_left
      (show bits s m+1 ≤ 2*bits s m by omega) 7)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact_mod_cast ha
  rw [pow_zero,mul_one] at hb
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity),?_,by exact_mod_cast hb,?_,?_⟩
  · rw [size,pow_succ' _ 800]
    exact Nat.mul_le_mul_right _ ht
  · unfold payment
    linarith only [hc]
  · linarith only [he]

theorem compares {w k D : ℕ} (hw : 2 ≤ w) (hd : 0 < D) (hr : 1000 ≤ r)
    (hlo : w^800 ≤ k) (hhi : k ≤ w^801) (hD : 10*(D+1)*amp D ≤ w) :
    w ≤ amp D*k ∧ amp D*k ≤ w^802 ∧ 10*(D+1)*(amp D*k) ≤ w^r ∧
    16 ≤ w^r := by
  have ha : 0 < amp D := by unfold amp; positivity
  have hh : amp D ≤ w := (Nat.le_mul_of_pos_left _ (by positivity)).trans hD
  have he : 0 < w := by omega
  refine ⟨((Nat.le_self_pow (by decide : 800 ≠ 0) w).trans hlo).trans
    (Nat.le_mul_of_pos_left _ ha),?_,?_,?_⟩
  · rw [pow_succ' w 801]
    exact Nat.mul_le_mul hh hhi
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul hD hhi).trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right he (by omega))
  exact (Nat.pow_le_pow_left hw 4).trans (Nat.pow_le_pow_right he (by omega))

theorem small (p : Good s d r) (hr : 1000 ≤ r) (hm : 0 < m)
    {a H : ℝ} (ha : 0 < a) (hu : a ≤ (W s m:ℝ)^802)
    (he : 10*H*(2*bits s m:ℝ)^4 ≤ W s m) (hg : 0 < H) :
    2*(a*(2*H+1)) ≤ (Z s d m:ℝ)^(11/100:ℝ) ∧
    a/(2*bits s m:ℝ)^2 ≤ Z s d m := by
  obtain ⟨hw,hb,_,_⟩ := initial p.toParameters hm
  have h0 : (100:ℝ) ≤ bits s m := by exact_mod_cast hb
  have ht : (1:ℝ) < W s m := by exact_mod_cast hw
  have hd := p.big
  have hs : 10000*d ≤ 8*s := by
    have := p.margin
    nlinarith
  have hx : W s m^10000 ≤ Z s d m := by
    rw [W,← pow_mul,Z]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.le_div_iff_mul_le (by omega),(powers s m).1]
    linarith only [Nat.mul_le_mul_left (step s m) hs]
  have hw' : 2*(2*H+1) ≤ (W s m:ℝ)^2 := by
    have hh := one_le_pow₀ (show (1:ℝ) ≤ 2*bits s m by linarith) (n := 4)
    have h2 : (2:ℝ) ≤ W s m := by exact_mod_cast hw
    nlinarith only [mul_le_mul_of_nonneg_left hh hg.le,he,h2,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (W s m))]
  have hx' : (W s m:ℝ)^10000 ≤ Z s d m := by exact_mod_cast hx
  constructor
  · calc
      _ = a*(2*(2*H+1)) := by ring
      _ ≤ (W s m:ℝ)^802 * (W s m:ℝ)^2 := mul_le_mul hu hw' (by positivity) (by positivity)
      _ ≤ (W s m:ℝ)^1100 := by
        rw [← pow_add]; exact pow_le_pow_right₀ ht.le (by decide)
      _ = ((W s m:ℝ)^10000)^(11/100:ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx' (by norm_num)
  exact (div_le_self ha.le (one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*bits s m))).trans
    (hu.trans ((pow_le_pow_right₀ ht.le (by decide : 802 ≤ 10000)).trans hx'))

end BPSW.NumberSample

#check @BPSW.NumberSample.growth
#check @BPSW.NumberSample.compares
#check @BPSW.NumberSample.small
#print axioms BPSW.NumberSample.growth
#print axioms BPSW.NumberSample.compares
#print axioms BPSW.NumberSample.small
