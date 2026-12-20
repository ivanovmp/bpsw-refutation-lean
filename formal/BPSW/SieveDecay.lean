import BPSW.SieveEnvelope

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveRadical

namespace BPSW.SieveDecay

theorem local_le (p : ℕ) (hp : 17 ≤ p) :
    SieveScreen.density p + (p : ℝ) ^ (-89/100 : ℝ) ≤ (p : ℝ) ^ (-1/4 : ℝ) := by
  let x : ℝ := p
  have hx : 17 ≤ x := by
    change (17 : ℝ) ≤ (p : ℝ)
    exact_mod_cast hp
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h16 : (16 : ℝ) ≤ x := by linarith
  have hQuarter : (2 : ℝ) ≤ x ^ (1/4 : ℝ) := by
    calc
      (2 : ℝ) = ((2 : ℝ)^4) ^ (1/4 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ = (16 : ℝ) ^ (1/4 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hHalf : (4 : ℝ) ≤ x ^ (1/2 : ℝ) := by
    calc
      (4 : ℝ) = ((4 : ℝ)^2) ^ (1/2 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      _ = (16 : ℝ) ^ (1/2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hDensity : SieveScreen.density p ≤ (3/4 : ℝ) * x ^ (-1/2 : ℝ) := by
    calc
      SieveScreen.density p ≤ 3 / x := by
        change 2 / (x - 1) ≤ 3 / x
        apply (div_le_div_iff₀ (by linarith : 0 < x - 1) hx0).2
        linarith
      _ = (3/4 : ℝ) * (4 * x ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        ring
      _ ≤ (3/4 : ℝ) * (x ^ (1/2 : ℝ) * x ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg hx0.le _)) (by norm_num)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have hProb : x ^ (-89/100 : ℝ) ≤ x ^ (-1/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  change SieveScreen.density p + x ^ (-89/100 : ℝ) ≤ x ^ (-1/4 : ℝ)
  calc
    _ ≤ (3/4 : ℝ) * x ^ (-1/2 : ℝ) + x ^ (-1/2 : ℝ) := add_le_add hDensity hProb
    _ ≤ 2 * x ^ (-1/2 : ℝ) := by linarith [Real.rpow_nonneg hx0.le (-1/2 : ℝ)]
    _ ≤ x ^ (1/4 : ℝ) * x ^ (-1/2 : ℝ) :=
      mul_le_mul_of_nonneg_right hQuarter (Real.rpow_nonneg hx0.le _)
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num

theorem modulus_le (D n : ℕ) (hD : 0 < D) (hn : 0 < n)
    (h : n ≤ D * modulus (required D n)^2) :
    (modulus (required D n) : ℝ) ^ (-1/4 : ℝ) ≤ ((D : ℝ) / n) ^ (1/8 : ℝ) := by
  let m := modulus (required D n)
  have hm : 0 < m := Finset.prod_pos fun p hp => (prime D n p hp).pos
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm.le
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hDiv : (n : ℝ) / D ≤ (m : ℝ)^2 := by
    apply (div_le_iff₀ hD').2
    rw [mul_comm]
    exact_mod_cast h
  change (m : ℝ) ^ (-1/4 : ℝ) ≤ ((D : ℝ) / n) ^ (1/8 : ℝ)
  calc
    _ = ((m : ℝ)^2) ^ (-1/8 : ℝ) := by
      rw [← Real.rpow_natCast_mul hm']
      norm_num
    _ ≤ ((n : ℝ) / D) ^ (-1/8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hn' hD') hDiv (by norm_num)
    _ = _ := by
      rw [show (-1/8 : ℝ) = -(1/8) by norm_num,
        Real.rpow_neg_eq_inv_rpow, inv_div]

theorem product_le (D n : ℕ) (hD : 0 < D) (hn : 0 < n)
    (hd : SievePaid.small ∣ D) (h : n ≤ D * modulus (required D n)^2) :
    (∏ p ∈ required D n, (SieveScreen.density p + (p : ℝ) ^ (-89/100 : ℝ))) ≤
      ((D : ℝ) / n) ^ (1/8 : ℝ) := by
  calc
    _ ≤ ∏ p ∈ required D n, (p : ℝ) ^ (-1/4 : ℝ) := by
      apply Finset.prod_le_prod
      · intro p hp
        have h17 : (17 : ℝ) ≤ p := by exact_mod_cast large hd hp
        exact add_nonneg (div_nonneg (by norm_num) (by linarith))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact fun p hp => local_le p (large hd hp)
    _ = (modulus (required D n) : ℝ) ^ (-1/4 : ℝ) := by
      rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), modulus, Nat.cast_prod]
    _ ≤ _ := modulus_le D n hD hn h

end BPSW.SieveDecay

#check @BPSW.SieveDecay.local_le
#check @BPSW.SieveDecay.modulus_le
#check @BPSW.SieveDecay.product_le
#print axioms BPSW.SieveDecay.local_le
#print axioms BPSW.SieveDecay.modulus_le
#print axioms BPSW.SieveDecay.product_le
