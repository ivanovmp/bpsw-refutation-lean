import BPSW.NumberMaster

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000

namespace BPSW.NumberMasterGap

/-- The three groups of exponents fit strictly below the fourth power. -/
theorem gap {a y τ b k d j u K s v : ℕ} (hd : d ≤ 2^v)
    (hy : 2*y ≤ τ*b*k) (hA : a*K ≤ τ*b*k*s) (hrest : 6+v+2*j+u ≤ τ*b*k*s) :
    12*((d*1*((2^y)^2)^s)*(2^(2*j)*(1+2^u*(2^a)^K))) < (2^τ)^((4*b*k)*s) := by
  let E := τ*b*k*s
  let U := (2 : ℕ)^u*(2^a)^K
  have hU : 1 ≤ U := by
    exact Nat.mul_pos (Nat.one_le_pow _ _ (by decide))
      (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide)))
  have h12 : 12*(1+U) ≤ (2 : ℕ)^6*U := by
    rw [show (2 : ℕ)^6 = 64 by decide]
    omega
  have hY : (((2 : ℕ)^y)^2)^s ≤ 2^E := by
    rw [← pow_mul, ← pow_mul, show y*(2*s) = 2*y*s by ring]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right s hy)
  have hAK : ((2 : ℕ)^a)^K ≤ 2^E := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hA
  have hE : 0 < E := by change 6+v+2*j+u ≤ E at hrest; omega
  calc
    _ = d*((2^y)^2)^s*2^(2*j)*(12*(1+U)) := by dsimp [U]; ring
    _ ≤ d*((2^y)^2)^s*2^(2*j)*(2^6*U) := Nat.mul_le_mul_left _ h12
    _ ≤ (2^v)*2^E*2^(2*j)*(2^6*(2^u*2^E)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hY))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAK))
    _ = 2^((6+v+2*j+u)+E+E) := by
      repeat rw [← pow_add]
      congr 1
      omega
    _ ≤ 2^(3*E) := Nat.pow_le_pow_right (by decide) (by change 6+v+2*j+u ≤ E at hrest; omega)
    _ < _ := by
      rw [← pow_mul, show τ*(4*b*k*s) = 4*E by dsimp [E]; ring]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Fit the lower-field numerator into the quota times the amplification power. -/
theorem lower {v b k C i t L a H : ℕ} (hv : 2*v^7 ≤ k) (hk : 0 < k) (ht : t ≤ k)
    (hH : 2^(4*b+2*C+i+7) ≤ H) (hL : H^k ≤ L^a) :
    64*2^(v^8+2*v^7)*(2^(4*b*k)*2^(2*(C*k))) ≤ 2^(v^8-i*t)*L^a := by
  have hi : i*t ≤ i*k := Nat.mul_le_mul_left _ ht
  have hsame : (4*b+2*C+i+7)*k = 4*b*k+2*(C*k)+i*k+7*k := by ring
  have he : v^8+2*v^7+4*b*k+2*(C*k)+6 ≤ (v^8-i*t)+(4*b+2*C+i+7)*k := by
    rw [hsame]
    omega
  have hpow : (2 : ℕ)^((4*b+2*C+i+7)*k) ≤ L^a := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hH k).trans hL
  calc
    _ = 2^(v^8+2*v^7+4*b*k+2*(C*k)+6) := by
      rw [show (64 : ℕ) = 2^6 by decide]
      repeat rw [← pow_add]
      congr 1
      omega
    _ ≤ 2^((v^8-i*t)+(4*b+2*C+i+7)*k) := Nat.pow_le_pow_right (by decide) he
    _ = 2^(v^8-i*t)*2^((4*b+2*C+i+7)*k) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

end BPSW.NumberMasterGap

#check @BPSW.NumberMasterGap.gap
#check @BPSW.NumberMasterGap.lower
#print axioms BPSW.NumberMasterGap.gap
#print axioms BPSW.NumberMasterGap.lower
