import BPSW.NumberMasterGap

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000

namespace BPSW.NumberRoom

private theorem correction {t Q : ℕ} (hQ : 2 ≤ Q) :
    1600 * (Q : ℝ)^2 * (((t : ℝ)+(t : ℝ)/8+t) * (1/(Q : ℝ)^128)) ≤ (t : ℝ)/8 := by
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₀ : (0 : ℝ) < Q := by linarith
  have hpow : (27200 : ℝ) ≤ (Q : ℝ)^126 := by
    calc
      _ ≤ (2 : ℝ)^15 := by norm_num
      _ ≤ (Q : ℝ)^15 := pow_le_pow_left₀ (by norm_num) hQ₂ _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ = (3400*(t : ℝ))/(Q : ℝ)^126 := by
      rw [show (128 : ℕ) = 2+126 by decide, pow_add]
      field_simp [hQ₀.ne']
      ring
    _ ≤ _ := (div_le_div_iff₀ (pow_pos hQ₀ _) (by norm_num)).mpr (by
      have hh := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) t)
      linarith only [hh])

/-- The degree, per-slot and correction allowances fit inside the room field. -/
theorem room {D k t Q s m b : ℕ} (hD : 1 ≤ D) (hk : 100*k ≤ t) (hs : s+1 ≤ k)
    (hm : m ≤ k) (hb : b*(100*D*k) ≤ t) (hQ : 2 ≤ Q) :
    (t : ℝ)/8 + (↑(s+1 : ℕ) : ℝ) * (1+(↑(D+1 : ℕ) : ℝ)*b) + (m : ℝ)*b +
      1600*(Q : ℝ)^2*(((t : ℝ)+(t : ℝ)/8+t)*(1/(Q : ℝ)^128)) ≤
        (t : ℝ) - 2*((t : ℝ)/8) - (k : ℝ)*b := by
  have hdegree : (s+1)*(D+1)*b + m*b + k*b ≤ 4*D*b*k := by
    calc
      _ ≤ k*(D+1)*b + k*b + k*b := Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))
          (Nat.mul_le_mul_right _ hm)) le_rfl
      _ = (D+3)*k*b := by ring
      _ ≤ (4*D)*k*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have hdegree' : (↑(s+1 : ℕ) : ℝ)*(↑(D+1 : ℕ) : ℝ)*b+(m : ℝ)*b+(k : ℝ)*b ≤
      4*(D : ℝ)*b*k := by exact_mod_cast hdegree
  have hb' : (b : ℝ)*(100*(D : ℝ)*k) ≤ t := by exact_mod_cast hb
  have hslots : (↑(s+1 : ℕ) : ℝ) ≤ (t : ℝ)/100 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast (show (s+1)*100 ≤ t by
      rw [mul_comm (s+1)]
      exact (Nat.mul_le_mul_left _ hs).trans hk)
  have hc := correction (t := t) hQ
  linarith only [hdegree', hb', hslots, hc, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

/-- The exact smallness field with the fixed dyadic value of the error. -/
theorem hsmall {z h s Q t : ℕ} (hbound : 12*z*h*s ≤ Q^64) :
    4*(z : ℝ)*((↑(h*s : ℕ) : ℝ)*(3*(t : ℝ)/(Q : ℝ)^64)) ≤ (t : ℝ) := by
  by_cases hQ : Q = 0
  · subst Q
    simp
  have hQ₀ : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)
  have h' : (12 : ℝ)*z*h*s ≤ (Q : ℝ)^64 := by exact_mod_cast hbound
  calc
    _ = (t : ℝ)*((12*(z : ℝ)*h*s)/(Q : ℝ)^64) := by
      push_cast
      ring
    _ ≤ (t : ℝ)*1 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (pow_pos hQ₀ _)).mpr (by rwa [one_mul])) (Nat.cast_nonneg _)
    _ = _ := mul_one _

end BPSW.NumberRoom

#check @BPSW.NumberRoom.room
#check @BPSW.NumberRoom.hsmall
#print axioms BPSW.NumberRoom.room
#print axioms BPSW.NumberRoom.hsmall
