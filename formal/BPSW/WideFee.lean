import BPSW.WideLate

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open BPSW.WideLate BPSW.TwistPrice

namespace BPSW.WideFee

theorem radius_eq (D b : ℕ) : radius D b = (C D : ℝ)*(Real.log b)^2/b := by
  unfold radius scale width fee C
  push_cast
  ring

theorem price {b D : ℕ} (hD : 1 ≤ D) (hb : 64 ≤ b) (hl : 2 ≤ Real.log b)
    (he : Real.log b ≤ (ell b : ℝ)) :
    start D b ≤ b ∧
    Real.exp (4*radius D b*((start D b : ℝ)*Real.log 2)) ≤ Real.sqrt b ∧
    ∀ m : ℕ, m ≤ 5*b →
      Real.exp (4*radius D b*((m : ℝ)*Real.log 2)) / (2 : ℝ)^(u D b) ≤ 1/(b : ℝ)^2 := by
  let c : ℝ := C D
  let L : ℝ := Real.log b
  let E : ℝ := ell b
  let a : ℝ := start D b
  let R : ℝ := radius D b
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hc : (1 : ℝ) ≤ c := by unfold c; exact_mod_cast (show 1 ≤ C D by unfold C; omega)
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hL : 0 ≤ L := by linarith only [show 2 ≤ L from hl]
  have hLE : L ≤ E := he
  have hE : 1 ≤ E := by linarith only [show 2 ≤ L from hl, hLE]
  have hE₀ : 0 < E := zero_lt_one.trans_le hE
  have hR : R = c*L^2/(b : ℝ) := radius_eq D b
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  have hlog₂ := SieveDyadic.log_bounds
  have hstart : a*(1024*c*E) ≤ (b : ℝ) := by
    unfold a c E
    exact_mod_cast (show start D b*(1024*C D*ell b) ≤ b from Nat.div_mul_le_self _ _)
  have hstart' : a ≤ (b : ℝ)/(1024*c*E) := (le_div_iff₀ (by positivity)).2 hstart
  have hearly : 4*R*(a*Real.log 2) ≤ L/2 := calc
    _ = (4*c*L^2/(b : ℝ))*a*Real.log 2 := by rw [hR]; ring
    _ ≤ (4*c*L^2/(b : ℝ))*a := mul_le_of_le_one_right (by positivity) hlog₂.2
    _ ≤ (4*c*L^2/(b : ℝ))*((b : ℝ)/(1024*c*E)) :=
      mul_le_mul_of_nonneg_left hstart' (by positivity)
    _ = L^2/(256*E) := by
      field_simp [hb₀.ne', hc₀.ne', hE₀.ne']
      ring
    _ ≤ L/256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [mul_le_mul_of_nonneg_left hLE hL]
    _ ≤ _ := by linarith only [hL]
  have hsqrt : Real.exp (L/2) = Real.sqrt b := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb₀]
    congr 1
    unfold L
    ring
  refine ⟨Nat.div_le_self _ _, (Real.exp_le_exp.mpr hearly).trans_eq hsqrt, ?_⟩
  intro m hm
  have hm' : (m : ℝ) ≤ 5*(b : ℝ) := by exact_mod_cast hm
  have hdyad : 4*R*((m : ℝ)*Real.log 2) ≤ 20*c*E^2 := calc
    _ ≤ 4*R*((m : ℝ)*1) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog₂.2 (Nat.cast_nonneg m)) (by positivity)
    _ ≤ 4*R*(5*(b : ℝ)) := mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hm') (by positivity)
    _ = 20*c*L^2 := by
      rw [hR]
      field_simp [hb₀.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLE 2) (by positivity)
  have hu : (u D b : ℝ) = 128*c*E^2 := by
    unfold u
    push_cast
    rfl
  have hU : 64*c*E^2 ≤ (u D b : ℝ)*Real.log 2 := by
    rw [hu]
    rw [show 64*c*E^2 = (128*c*E^2)*(1/2) by ring]
    exact mul_le_mul_of_nonneg_left hlog₂.1 (by positivity)
  have hsmall : L ≤ c*E^2 := calc
    _ ≤ E := hLE
    _ ≤ E^2 := by rw [pow_two]; exact le_mul_of_one_le_right hE₀.le hE
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hc
  have hgap : 4*R*((m : ℝ)*Real.log 2)-(u D b : ℝ)*Real.log 2 ≤ -2*L := calc
    _ ≤ 20*c*E^2 - 64*c*E^2 := sub_le_sub hdyad hU
    _ ≤ _ := by linarith only [hsmall, mul_nonneg hc₀.le (sq_nonneg E)]
  have hexp : (2 : ℝ)^(u D b) = Real.exp ((u D b : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hexp, ← Real.exp_sub]
  refine (Real.exp_le_exp.mpr hgap).trans_eq ?_
  rw [show -2*L = -(↑(2 : ℕ) * Real.log (b : ℝ)) by unfold L; push_cast; ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hb₀, one_div]

end BPSW.WideFee

#check @BPSW.WideFee.radius_eq
#check @BPSW.WideFee.price
#print axioms BPSW.WideFee.radius_eq
#print axioms BPSW.WideFee.price
