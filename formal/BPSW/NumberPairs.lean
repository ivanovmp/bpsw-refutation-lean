import BPSW.NumberMix

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000

namespace BPSW.NumberPairs

/-- Isolate the real power in the upper bound for the number of pairs. -/
theorem rpow_le (r : ℕ) :
    (↑((2 : ℕ)^(64*r)) : ℝ)^(-29/100 : ℝ) ≤ ((2 : ℝ)^(16*r))⁻¹ := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have hbase : 1 ≤ (2 : ℝ)^(64*r) := one_le_pow₀ (by norm_num)
  refine (Real.rpow_le_rpow_of_exponent_le hbase
    (show (-29/100 : ℝ) ≤ -((4 : ℝ)⁻¹) by norm_num)).trans_eq ?_
  have he : (2 : ℝ)^(64*r) = ((2 : ℝ)^(16*r))^4 := by
    rw [← pow_mul]
    congr 1
    omega
  have hc := Real.pow_rpow_inv_natCast (x := (2 : ℝ)^(16*r)) (n := 4)
    (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat] at hc
  rw [Real.rpow_neg (by positivity), he, ← one_div (4 : ℝ), hc]

private theorem first {r B y : ℕ} (hy : 64*r ≤ y) (hB : 4*B ≤ 2^r) :
    2^y * (B * (2 * (2^y / 2^(64*r) + 1))) ≤ ((2 : ℕ)^(y-7*r))^2 := by
  have he : (2 : ℕ)^y = 2^(64*r) * 2^(y-64*r) := by
    rw [← pow_add]
    congr 1
    omega
  have hq : (2 : ℕ)^y / 2^(64*r) = 2^(y-64*r) :=
    Nat.div_eq_of_eq_mul_left (by positivity) (by simpa only [mul_comm] using he)
  rw [hq]
  have hq₁ : 1 ≤ (2 : ℕ)^(y-64*r) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^y * ((4*B) * 2^(y-64*r)) := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ B * (2 * (2^(y-64*r) + 2^(y-64*r))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hq₁ _))
        _ = _ := by ring
    _ ≤ 2^y * (2^r * 2^(y-64*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
    _ = 2^(y+(r+(y-64*r))) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem second {r B w y : ℕ} (hy : 64*r ≤ y) (hw : w+1 ≤ 2^r) (hB : 4*B+2 ≤ r) :
    (↑(w+1 : ℕ) : ℝ) *
      (4^(B+B) * (2*(↑((2 : ℕ)^y) : ℝ))^2 *
        (↑((2 : ℕ)^(64*r)) : ℝ)^(-29/100 : ℝ)) ≤ ((2 : ℝ)^(y-7*r))^2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcost : (4 : ℝ)^(B+B) * (2*(2 : ℝ)^y)^2 = (2 : ℝ)^(4*B+2) * (2 : ℝ)^(y*2) := by
    have hfour : (4 : ℝ)^(B+B) = (2 : ℝ)^(4*B) := by
      rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]
      congr 1
      omega
    rw [hfour, mul_pow, ← pow_mul, pow_add, mul_assoc]
  have hcoef : (↑(w+1 : ℕ) : ℝ) * ((2 : ℝ)^(4*B+2) * (2 : ℝ)^(y*2)) ≤
      (2 : ℝ)^(2*r+2*y) := by
    have hw' : (↑(w+1 : ℕ) : ℝ) ≤ (2 : ℝ)^r := by exact_mod_cast hw
    have hpow : (2 : ℝ)^(4*B+2) ≤ (2 : ℝ)^r := pow_le_pow_right₀ (by norm_num) hB
    calc
      _ ≤ (2 : ℝ)^r * ((2 : ℝ)^r * (2 : ℝ)^(y*2)) := by
        exact mul_le_mul hw' (mul_le_mul_of_nonneg_right hpow (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  calc
    _ = ((↑(w+1 : ℕ) : ℝ) * ((2 : ℝ)^(4*B+2) * (2 : ℝ)^(y*2))) *
        (↑((2 : ℕ)^(64*r)) : ℝ)^(-29/100 : ℝ) := by
      rw [hcost]
      ring
    _ ≤ (2 : ℝ)^(2*r+2*y) * ((2 : ℝ)^(16*r))⁻¹ :=
      mul_le_mul hcoef (rpow_le r) (by positivity) (by positivity)
    _ = _ := by
      rw [show 2*r+2*y = (y-7*r)*2 + 16*r by omega, pow_add, mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one, pow_mul]

/-- The arithmetic estimate for the actual pair count at the selected dyadic scale. -/
theorem bound {r B w y : ℕ} (hr : 1 ≤ r) (hy : 64*r ≤ y) (hw : w+1 ≤ 2^r)
    (hB : 4*B+2 ≤ r) (hB' : 4*B ≤ 2^r) :
    SieveMixBuild.pairs (2^y) B (2^(64*r)) w + 2 ≤ ((2 : ℝ)^(y-4*r))^2 := by
  let E : ℝ := ((2 : ℝ)^(y-7*r))^2
  have hfirst :
      (↑(2^y * (B * (2 * (2^y / 2^(64*r) + 1))) : ℕ) : ℝ) ≤ E := by
    dsimp [E]
    exact_mod_cast first hy hB'
  have hsecond := second hy hw hB
  have hsmall : (2 : ℝ) ≤ E := by
    dsimp [E]
    rw [← pow_mul]
    simpa only [pow_one] using (show (2 : ℝ)^1 ≤ (2 : ℝ)^((y-7*r)*2) from
      pow_le_pow_right₀ (by norm_num) (by omega))
  have hscale : (3 : ℝ) ≤ (2 : ℝ)^(6*r) := by
    exact (by norm_num : (3 : ℝ) ≤ (2 : ℝ)^2).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ E+E+E := by
      unfold SieveMixBuild.pairs
      exact add_le_add (add_le_add hfirst hsecond) hsmall
    _ = 3*E := by ring
    _ ≤ (2 : ℝ)^(6*r)*E := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ = _ := by
      dsimp [E]
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      omega

end BPSW.NumberPairs

#check @BPSW.NumberPairs.rpow_le
#check @BPSW.NumberPairs.bound
#print axioms BPSW.NumberPairs.rpow_le
#print axioms BPSW.NumberPairs.bound
