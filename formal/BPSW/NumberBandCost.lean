import BPSW.CleanBand

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000

namespace BPSW.NumberBandCost

private theorem payment {f n e k : ℕ} (h : f+n+2*k+2 ≤ e) :
    (2 : ℝ)^f * ((2 : ℝ)^n/(2 : ℝ)^e) ≤ 1/(2 : ℝ)^(2*k+2) := by
  rw [← mul_div_assoc, ← pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem decay (n : ℕ) :
    (((2 : ℝ)^n)^2)^(-68/100 : ℝ) ≤ 1/(2 : ℝ)^n := by
  have hbase : 1 ≤ ((2 : ℝ)^n)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine (Real.rpow_le_rpow_of_exponent_le hbase
    (show (-68/100 : ℝ) ≤ -((2 : ℝ)⁻¹) by norm_num)).trans_eq ?_
  have hroot := Real.pow_rpow_inv_natCast (x := (2 : ℝ)^n) (n := 2)
    (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat] at hroot
  rw [Real.rpow_neg (by positivity), ← one_div (2 : ℝ), hroot, one_div]

/-- Three integer exponent comparisons pay for the square root of the slice charge. -/
theorem bound {X T Z A B H W : ℕ} {d : PrimeStage.Scalars X T Z A B H W}
    (b : CleanBand.Slice d) {r l p v a k f : ℕ}
    (hhi : b.hi = 2^(2*r)) (hL : b.L = 2^l) (hq : b.q = 2^p) (hj : b.j+1 ≤ 2^v)
    (he : b.e = b.h) (hZ : Z = 2^(2*a)) (hc : CleanNeeds.ceiling d ≤ 2^v)
    (heta : d.a*(2*d.G+1)/Z ≤ 1/(2 : ℝ)^a)
    (hf : f = 6*(d.s+1)+2*(d.s+1)*(d.D+1)*l)
    (h₁ : f+v+12*r+2*d.K+2*d.s+2*k+2 ≤ p*d.s)
    (h₂ : f+d.K+2*k+2 ≤ a*(b.h+1))
    (h₃ : f+v+p+v+2*k+2 ≤ a*(b.h+1)) :
    Real.sqrt (CleanBand.charge b (CleanNeeds.ceiling d)) ≤ 1/(2 : ℝ)^k := by
  let c : ℝ := CleanNeeds.ceiling d
  let η : ℝ := d.a*(2*d.G+1)/Z
  let E := a*(b.h+1)
  let u : ℝ := 1/(2 : ℝ)^(2*k+2)
  have hc' : c ≤ (2 : ℝ)^v := by dsimp [c]; exact_mod_cast hc
  have hj' : (↑(b.j+1 : ℕ) : ℝ) ≤ (2 : ℝ)^v := by exact_mod_cast hj
  have hF : b.F = ((2 : ℝ)^E)^2 := by
    have hZ' : (Z : ℝ) = (2 : ℝ)^(2*a) := by exact_mod_cast hZ
    rw [b.hf, he, Nat.cast_pow, hZ', ← pow_mul, ← pow_mul]
    congr 1
    dsimp [E]
    ring
  have hout :
      (8 : ℝ)^(2*(d.s+1)) * (↑((b.L^2)^((d.s+1)*(d.D+1)) : ℕ) : ℝ) = (2 : ℝ)^f := by
    have h8 : (8 : ℝ)^(2*(d.s+1)) = (2 : ℝ)^(6*(d.s+1)) := by
      rw [show (8 : ℝ) = 2^3 by norm_num, ← pow_mul]
      congr 1
      ring
    have hLpow : (↑((b.L^2)^((d.s+1)*(d.D+1)) : ℕ) : ℝ) =
        (2 : ℝ)^(2*(d.s+1)*(d.D+1)*l) := by
      rw [hL, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [h8, hLpow, ← pow_add, hf]
  have htop : (((b.hi : ℝ)^2)^3) = (2 : ℝ)^(12*r) := by
    rw [hhi, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
    congr 1
    omega
  have hqPow : (4/(b.q : ℝ))^d.s = (2 : ℝ)^(2*d.s)/(2 : ℝ)^(p*d.s) := by
    rw [hq, Nat.cast_pow, Nat.cast_ofNat, div_pow, show (4 : ℝ) = 2^2 by norm_num,
      ← pow_mul, ← pow_mul]
  have hfirst :
      c * ((((b.hi : ℝ)^2)^3) * (2 : ℝ)^(d.K+d.K)) * (4/(b.q : ℝ))^d.s ≤
        (2 : ℝ)^(v+12*r+2*d.K+2*d.s)/(2 : ℝ)^(p*d.s) := by
    rw [htop, hqPow]
    calc
      _ ≤ (2 : ℝ)^v * ((2 : ℝ)^(12*r)*(2 : ℝ)^(d.K+d.K)) *
          ((2 : ℝ)^(2*d.s)/(2 : ℝ)^(p*d.s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (by positivity)) (by positivity)
      _ = _ := by
        rw [← mul_div_assoc, ← pow_add, ← pow_add, ← pow_add]
        congr 2
        omega
  have hη : 0 ≤ η := div_nonneg (mul_nonneg d.ha.le (by linarith [d.hG.le])) (Nat.cast_nonneg _)
  have hsecond : (2 : ℝ)^d.K * η^(b.h+1) ≤ (2 : ℝ)^d.K/(2 : ℝ)^E := by
    calc
      _ ≤ (2 : ℝ)^d.K * (1/(2 : ℝ)^a)^(b.h+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη heta _) (by positivity)
      _ = _ := by rw [div_pow, one_pow, ← pow_mul, mul_one_div]
  have hdecay : b.F^(-68/100 : ℝ) ≤ 1/(2 : ℝ)^E := by rw [hF]; exact decay E
  have hq' : (b.q : ℝ) = (2 : ℝ)^p := by rw [hq, Nat.cast_pow, Nat.cast_ofNat]
  have hthird :
      c * ((b.q : ℝ)*(↑(b.j+1 : ℕ) : ℝ)) * b.F^(-68/100 : ℝ) ≤
        (2 : ℝ)^(v+p+v)/(2 : ℝ)^E := by
    rw [hq']
    have hF₀ : 0 ≤ b.F := by rw [hF]; positivity
    have hc₀ : 0 ≤ c := Nat.cast_nonneg _
    calc
      _ ≤ (2 : ℝ)^v * ((2 : ℝ)^p*(2 : ℝ)^v) * (1/(2 : ℝ)^E) :=
        mul_le_mul (mul_le_mul hc' (mul_le_mul_of_nonneg_left hj' (by positivity))
          (by positivity) (by positivity)) hdecay (Real.rpow_nonneg hF₀ _) (by positivity)
      _ = _ := by rw [mul_one_div, ← pow_add, ← pow_add]; congr 2; omega
  have hp₁ : f+(v+12*r+2*d.K+2*d.s)+2*k+2 ≤ p*d.s := by omega
  have hp₃ : f+(v+p+v)+2*k+2 ≤ a*(b.h+1) := by omega
  have hb₁ := (mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ (2 : ℝ)^f)).trans (payment hp₁)
  have hb₂ := (mul_le_mul_of_nonneg_left hsecond (by positivity : 0 ≤ (2 : ℝ)^f)).trans (payment h₂)
  have hb₃ := (mul_le_mul_of_nonneg_left hthird (by positivity : 0 ≤ (2 : ℝ)^f)).trans (payment hp₃)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hcharge : CleanBand.charge b (CleanNeeds.ceiling d) ≤ (1/(2 : ℝ)^k)^2 := by
    unfold CleanBand.charge
    rw [hout, mul_add, mul_add]
    calc
      _ ≤ u+(u+u) := add_le_add hb₁ (add_le_add hb₂ hb₃)
      _ ≤ 4*u := by linarith only [hu]
      _ = _ := by
        dsimp [u]
        rw [show 2*k+2 = k*2+2 by omega, pow_add, div_pow, one_pow, ← pow_mul]
        norm_num
        ring
  exact (Real.sqrt_le_sqrt hcharge).trans_eq (Real.sqrt_sq (by positivity))

end BPSW.NumberBandCost

#check @BPSW.NumberBandCost.bound
#print axioms BPSW.NumberBandCost.bound
