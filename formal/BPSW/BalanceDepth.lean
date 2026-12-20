import BPSW.ShortTail
import BPSW.SieveDyadic
import BPSW.TwistPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.BalanceDepth

def depth (v : ℕ) : ℕ := 216 + 2000*v

theorem depth_even (v : ℕ) : Even (depth v) := by
  refine ⟨108 + 1000*v, ?_⟩
  unfold depth
  omega

theorem log_cutoff (v : ℕ) : Real.log (↑(2^v : ℕ) : ℝ) ≤ v := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg v) SieveDyadic.log_bounds.2

theorem fee {b v : ℕ} (hb : 0 < b) (hhi : b ≤ 2^(4*v)) :
    ShortTail.fee (depth v) ≤ 1/(b : ℝ)^1000 := by
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast hb
  have hhiR : (b : ℝ) ≤ (2 : ℝ)^(4*v) := by exact_mod_cast hhi
  have hpow : (b : ℝ)^1000 ≤ (4 : ℝ)^(2000*v) := calc
    _ ≤ ((2 : ℝ)^(4*v))^1000 := pow_le_pow_left₀ hb₀.le hhiR _
    _ = ((2 : ℝ)^2)^(2000*v) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    _ = _ := by norm_num
  have h216 : Real.exp 216 ≤ (4 : ℝ)^216 := calc
    _ = (Real.exp 1)^216 := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le SieveDyadic.exp_bounds.2 _
  unfold ShortTail.fee
  apply (div_le_div_iff₀ (by positivity) (pow_pos hb₀ _)).2
  calc
    _ ≤ (4 : ℝ)^216 * (4 : ℝ)^(2000*v) :=
      mul_le_mul h216 hpow (pow_nonneg hb₀.le _) (by positivity)
    _ = _ := by rw [depth, pow_add, one_mul]

theorem width {b d v : ℕ} (hv : 1 ≤ v) (hvD : 10^9*d ≤ v) (hlo : v^4 ≤ b)
    (hhi : b ≤ 2^(4*v)) :
    2 * TwistPrice.width (10000*d) b *
      Real.log (↑((2^v)^(2*depth v+4) : ℕ) : ℝ) ≤ Real.log 2 := by
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hb : 1 ≤ b := (Nat.one_le_pow _ _ hv).trans hlo
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hloR : (v : ℝ)^4 ≤ b := by exact_mod_cast hlo
  have hvDR : (720000000 : ℝ)*d ≤ v := by
    exact_mod_cast (show 720000000*d ≤ v from
      (Nat.mul_le_mul_right d (by decide : 720000000 ≤ 10^9)).trans hvD)
  have hhiR : (b : ℝ) ≤ (2 : ℝ)^(4*v) := by exact_mod_cast hhi
  have hlogB₀ : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  have hlogB : Real.log b ≤ 4*(v : ℝ) := calc
    _ ≤ Real.log ((2 : ℝ)^(4*v)) := Real.log_le_log hb₀ hhiR
    _ = (4*(v : ℝ))*Real.log 2 := by rw [Real.log_pow]; push_cast; norm_num
    _ ≤ _ := mul_le_of_le_one_right (by positivity) SieveDyadic.log_bounds.2
  let J := Real.log (↑((2^v)^(2*depth v+4) : ℕ) : ℝ)
  have hJ₀ : 0 ≤ J := by
    unfold J
    push_cast
    apply Real.log_nonneg
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hr : (↑(2*depth v+4 : ℕ) : ℝ) ≤ 4500*(v : ℝ) := by
    exact_mod_cast (show 2*depth v+4 ≤ 4500*v by unfold depth; omega)
  have hJ : J ≤ 4500*(v : ℝ)^2 := calc
    _ = (↑(2*depth v+4 : ℕ) : ℝ) * Real.log (↑(2^v : ℕ) : ℝ) := by
      unfold J
      rw [Nat.cast_pow, Real.log_pow]
    _ ≤ (4500*(v : ℝ)) * v :=
      mul_le_mul hr (log_cutoff v) (Real.log_nonneg (by
        exact_mod_cast (Nat.one_le_pow v 2 (by decide)))) (by positivity)
    _ = _ := by ring
  have hm : 2*(10000*(d : ℝ))*(4*(v : ℝ))*(4500*(v : ℝ)^2) ≤ (b : ℝ)/2 := calc
    _ = ((720000000*(d : ℝ))*(v : ℝ)^3)/2 := by ring
    _ ≤ ((v : ℝ)^4)/2 := by
      rw [show (v : ℝ)^4 = v*(v : ℝ)^3 by rw [pow_succ']]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvDR (by positivity)) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right hloR (by norm_num)
  change 2 * TwistPrice.width (10000*d) b * J ≤ Real.log 2
  unfold TwistPrice.width
  push_cast
  calc
    _ = (2 * (10000*(d : ℝ)) * Real.log b * J) / b := by ring
    _ ≤ (2 * (10000*(d : ℝ)) * (4*(v : ℝ)) * (4500*(v : ℝ)^2)) / b := by
      apply div_le_div_of_nonneg_right _ hb₀.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlogB (by positivity)) hJ hJ₀ (by positivity)
    _ ≤ 1/2 := (div_le_iff₀ hb₀).2 (by linarith only [hm])
    _ ≤ _ := SieveDyadic.log_bounds.1

theorem size {b d v : ℕ} (hd : 0 < d) (hv : 1 ≤ v) (hvD : 10^9*d ≤ v)
    (hlo : v^4 ≤ b) (hhi : b ≤ 2^(4*v)) :
    2^v < 2^(b/d) ∧ (2^v)^(2*depth v+5)*(196*v)*b^1000 ≤ 2^(b/d) := by
  have hroom : 8633*v^2 ≤ b/d := (Nat.le_div_iff_mul_le hd).2 (calc
    _ = (8633*d)*v^2 := by ring
    _ ≤ v*v^2 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right d (by decide : 8633 ≤ 10^9)).trans hvD)
    _ = v^3 := by ring
    _ ≤ v^4 := Nat.pow_le_pow_right hv (by decide)
    _ ≤ _ := hlo)
  have hsmall : v < 8633*v^2 := by
    have hv₂ : v ≤ v^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact hv₂.trans_lt (by nlinarith only [show 1 ≤ v^2 by exact Nat.one_le_pow _ _ hv])
  refine ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (hsmall.trans_le hroom), ?_⟩
  have hb' : b^1000 ≤ 2^(4000*v) := calc
    _ ≤ (2^(4*v))^1000 := Nat.pow_le_pow_left hhi _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  calc
    _ ≤ (2^v)^(2*depth v+5) * 2^(196*v) * 2^(4000*v) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) hb'
    _ = 2^(v*(2*depth v+5)+196*v+4000*v) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2^(8633*v^2) := by
      apply Nat.pow_le_pow_right (by decide)
      unfold depth
      have hv₂ : v ≤ v^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      nlinarith only [hv₂]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hroom

end BPSW.BalanceDepth

#check @BPSW.BalanceDepth.depth_even
#check @BPSW.BalanceDepth.log_cutoff
#check @BPSW.BalanceDepth.fee
#check @BPSW.BalanceDepth.width
#check @BPSW.BalanceDepth.size
#print axioms BPSW.BalanceDepth.depth_even
#print axioms BPSW.BalanceDepth.log_cutoff
#print axioms BPSW.BalanceDepth.fee
#print axioms BPSW.BalanceDepth.width
#print axioms BPSW.BalanceDepth.size
