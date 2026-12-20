import BPSW.CleanScale

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.CleanScale BPSW.PrimeStage

namespace BPSW.NumberPlan

variable {X T Z U P H W v z j k n : ℕ}

theorem scale {c t J : ℝ} (ht : 0 ≤ t) (hc : c ≤ 3*t) (hj : 1 ≤ J) :
    t*(c*(1/J^128)) ≤ (3*t/J^64)^2 := by
  have hp : 0 < J := by linarith
  rw [div_pow,← pow_mul,show 64*2 = (128:ℕ) by decide,← mul_div_assoc,
      mul_one,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hc ht,sq_nonneg t]

theorem power {J t y : ℝ} (ht : 0 ≤ t) (hj : 1 ≤ J) (hy : y ≤ J^384) :
    y*(t/J^512) ≤ t*(1/J^128) := by
  have hp : 0 < J := by linarith
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ J^384*t*J^128 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hy ht) (by positivity)
    _ = _ := by rw [mul_comm _ t,mul_assoc,← pow_add]

noncomputable def make (d : Scalars X T Z U P H W)
    (v z j i L H' k t Q N B : ℕ) (p : ℝ)
    (hj : 1 ≤ j) (ht : 0 < t) (hcap : cap d ≤ 3*d.t)
    (hn : X^d.K ≤ 2^N) (hh : t^d.K*X^(k-1) ≤ H')
    (hx : X ≤ z) (hr : (hi v)^2 ≤ z^B) : Plan d v z where
  m := i
  j := j
  L := L
  H := H'
  k := k
  t := t
  e := 3*(d.t:ℝ)/(j:ℝ)^64
  quota := Q
  N := N
  width := B
  lists := Q
  loss := Q
  p := p
  ζ := 1/(j:ℝ)^128
  ε := (d.t:ℝ)/(j:ℝ)^512
  hz := by positivity
  hN := hn
  quota_le := le_rfl
  hs := div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast hj))
  he := by positivity
  scaleF := scale (by positivity) hcap (by exact_mod_cast hj)
  hδ := by
    simpa only [one_mul] using power (t := (d.t:ℝ)) (J := j) (y := 1) (by positivity)
      (by exact_mod_cast hj) (one_le_pow₀ (by exact_mod_cast hj))
  power := NumberPlan.power (by positivity) (by exact_mod_cast hj)
    (pow_le_pow_right₀ (by exact_mod_cast hj) (by decide : 2 ≤ 384))
  ht := ht
  hH := hh
  hx := hx
  rough := hr

end BPSW.NumberPlan

#check @BPSW.NumberPlan.scale
#check @BPSW.NumberPlan.power
#check @BPSW.NumberPlan.make
#print axioms BPSW.NumberPlan.scale
#print axioms BPSW.NumberPlan.power
#print axioms BPSW.NumberPlan.make
