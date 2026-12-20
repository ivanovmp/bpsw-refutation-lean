import BPSW.SieveMean

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 650000
open BPSW.SieveMean

namespace BPSW.SieveMeanPrice

variable {b k Y₀ Y U F : ℕ} {A : ℝ}

theorem root_le (hb : 1 ≤ b) (h0 : b^10000 ≤ Y₀) (hY : Y ≤ b*Y₀) :
    Nat.sqrt Y * b^300 ≤ Y₀ := by
  have hh : b^(1+300*2) ≤ Y₀ :=
    (Nat.pow_le_pow_right hb (by decide : 1+300*2 ≤ 10000)).trans h0
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,← pow_mul]
  calc
    _ ≤ b*Y₀ * b^(300*2) := Nat.mul_le_mul_right _ ((Nat.sqrt_le' Y).trans hY)
    _ = Y₀ * b^(1+300*2) := by rw [pow_add,pow_one]; ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ hh

theorem prime_error (hb : 1 ≤ b) (h0 : b^10000 ≤ Y₀) (hY : Y ≤ b*Y₀)
    (hk : (k:ℝ)+1 ≤ A) (hl : 1 ≤ 1+Real.log Y) (hu : 1+Real.log Y ≤ A)
    (ha : A^2 ≤ b) :
    error k Y₀ Y ≤ 1/(b:ℝ)^201 := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  have hy : 0 < Y₀ := lt_of_lt_of_le (by positivity) h0
  have hh : (Nat.sqrt Y:ℝ)* (b:ℝ)^300 ≤ Y₀ := by exact_mod_cast root_le hb h0 hY
  have he : (k:ℝ)*(1+Real.log Y) ≤ b := (mul_le_mul (by linarith : (k:ℝ) ≤ A)
    hu (by linarith) (by linarith)).trans (by rwa [← sq])
  have hi : (1:ℝ) ≤ b := by exact_mod_cast hb
  unfold error
  calc
    _ = ((Nat.sqrt Y:ℝ) * ((k:ℝ)*(1+Real.log Y))) / Y₀ := by ring
    _ ≤ ((Nat.sqrt Y:ℝ) * b) / Y₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc,← pow_succ']
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi
        (by decide : 201+1 ≤ 300)) (by positivity)).trans hh

theorem short (hU : 0 < U) (hy : 0 < Y₀) (h : F^3*U^2 ≤ Y₀)
    (hl : 1 ≤ 1+Real.log Y) :
    (F:ℝ)^2 * SieveMangoldt.fee U Y₀ Y F ≤ 4*(1+Real.log Y) := by
  have hh : (F:ℝ)^3*(U:ℝ)^2 ≤ Y₀ := by exact_mod_cast h
  have hi : (U:ℝ) ≤ (U:ℝ)^2 :=
    le_self_pow₀ (by exact_mod_cast hU) (by decide)
  have he := (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (F:ℝ)^3)).trans hh
  have hp : 0 ≤ 1+Real.log Y := by linarith
  unfold SieveMangoldt.fee
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_right he hp,mul_le_mul_of_nonneg_right hh hp]

theorem long (hU : 0 < U) (h : F^4 ≤ U) (hk : (k:ℝ)+1 ≤ A)
    (hl : 1 ≤ 1+Real.log Y) (hu : 1+Real.log Y ≤ A) :
    SieveTypeTwo.cost k U Y F ≤ 6*A^6 := by
  have hh : (F:ℝ)^4 ≤ U := by exact_mod_cast h
  have hp : 0 ≤ 1+Real.log Y := by linarith
  have ha : 1 ≤ A := hl.trans hu
  have he : SieveBilinear.H U Y F ≤ 3*A := by
    have hu' : (F:ℝ)^2 * ((U:ℝ)⁻¹ * (2*(F:ℝ)^2)) ≤ 2 := by
      field_simp
      linarith
    unfold SieveBilinear.H
    linarith
  have hi : (1+Real.log Y)^4 + (1+Real.log Y)^3 ≤ 2*A^4 := by
    linarith [pow_le_pow_left₀ hp hu 4, pow_le_pow_right₀ hl (by decide : 3 ≤ 4)]
  unfold SieveTypeTwo.cost
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul he hi (by positivity)
    (by linarith)) (by positivity : 0 ≤ (k:ℝ)+1)) ?_
  exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq
    (by ring)

theorem bound (hb : 1 ≤ b) (h0 : b^10000 ≤ Y₀) (hY : Y ≤ b*Y₀)
    (hk : (k:ℝ)+1 ≤ A) (hl : 1 ≤ 1+Real.log Y) (hu : 1+Real.log Y ≤ A)
    (ha : A^2 ≤ b) :
    SieveMean.cost k (b^1000) Y₀ Y (b^100) ≤ 11*A^6 := by
  have hp : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ht : 1 ≤ A := hl.trans hu
  have hU : 0 < b^1000 := by positivity
  have hy : 0 < Y₀ := lt_of_lt_of_le (by positivity) h0
  have h1 : (b^100)^3*(b^1000)^2 ≤ Y₀ := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact (Nat.pow_le_pow_right hb (by decide : 100*3+1000*2 ≤ 10000)).trans h0
  have h2 : (b^100)^4 ≤ b^1000 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hb (by decide)
  have he : ((b^100:ℕ):ℝ)^2 * error k Y₀ Y ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (prime_error hb h0 hY hk hl hu ha) (by positivity)).trans ?_
    rw [Nat.cast_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ hp (by decide)
  unfold SieveMean.cost SieveMangoldt.cost
  linarith [short hU hy h1 hl,long hU h2 hk hl hu,one_le_pow₀ ht (n := 6),
    le_self_pow₀ ht (by decide : (6:ℕ) ≠ 0)]

end BPSW.SieveMeanPrice

#check @BPSW.SieveMeanPrice.root_le
#check @BPSW.SieveMeanPrice.prime_error
#check @BPSW.SieveMeanPrice.short
#check @BPSW.SieveMeanPrice.long
#check @BPSW.SieveMeanPrice.bound
#print axioms BPSW.SieveMeanPrice.root_le
#print axioms BPSW.SieveMeanPrice.prime_error
#print axioms BPSW.SieveMeanPrice.short
#print axioms BPSW.SieveMeanPrice.long
#print axioms BPSW.SieveMeanPrice.bound
