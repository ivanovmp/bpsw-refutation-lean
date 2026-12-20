import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.MinorSaving

private theorem linear_le (n : ℕ) (hn : 8 ≤ n) : 16*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      rw [pow_succ]
      exact (show 16*(n+1) ≤ (16*n)*2 by omega).trans (Nat.mul_le_mul_right 2 ih)

private theorem support {n q H : ℕ} (hn : 32 ≤ n) (hq : n = 2*q)
    (hH : 1 ≤ H) (hpow : H^2 ≤ 2^n) : 16*(16*(1024*q*H+1)) ≤ 4^n := by
  have hH' : H ≤ (2:ℕ)^q := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    rwa [← pow_mul, mul_comm q 2, ← hq]
  have hqH : 1 ≤ q*H := Nat.mul_pos (by omega) hH
  have hC : 16*(1024*q*H+1) ≤ n*2^n := calc
    _ ≤ 16*(1024*q*H+q*H) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hqH _)
    _ = 16400*(q*H) := by ring
    _ ≤ 32768*(q*H) := Nat.mul_le_mul_right _ (by decide)
    _ = n*((2:ℕ)^14*H) := by rw [hq]; ring
    _ ≤ n*((2:ℕ)^14*2^q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH')
    _ = n*2^(14+q) := by rw [pow_add]
    _ ≤ n*2^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 16*(n*2^n) := Nat.mul_le_mul_left _ hC
    _ = (16*n)*2^n := by rw [mul_assoc]
    _ ≤ 2^n*2^n := Nat.mul_le_mul_right _ (linear_le n (by omega))
    _ = _ := (mul_pow (2 : ℕ) 2 n).symm

theorem bound {b U V H n q : ℕ} {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ)
    (hb : 1 ≤ b) (hU : 0 < U) (hV : 0 < V) (hn : 32 ≤ n) (hq : n = 2*q)
    (hH : 1 ≤ H) (hpow : H^2 ≤ 2^n)
    (hm : μ*(b:ℝ)^(26*n) ≤ 16*(U:ℝ)*V)
    (hc : x^n * (16*(U:ℝ)*V*(b:ℝ)^8) ≤
      (16*(U:ℝ)*V*(b:ℝ)^8)^n * ↑(16*(1024*q*H+1):ℕ) * ((b:ℝ)^4)^2 * μ) :
    x ≤ 64*(U:ℝ)*V/(b:ℝ)^18 := by
  let B : ℝ := b
  let W : ℝ := 16*(U:ℝ)*V
  let E : ℝ := W*B^8
  let C : ℝ := ↑(16*(1024*q*H+1):ℕ)
  have hB : 0 < B := by
    change (0 : ℝ) < (b : ℝ)
    exact_mod_cast (show 0 < b by omega)
  have hW : 0 < W := by unfold W; positivity
  have hE : 0 < E := mul_pos hW (pow_pos hB _)
  have hCp : 0 ≤ C := Nat.cast_nonneg _
  have hCn : C ≤ (4:ℝ)^n := by
    have hh := (Nat.le_mul_of_pos_left (16*(1024*q*H+1)) (by decide : 0 < 16)).trans
      (support hn hq hH hpow)
    dsimp only [C]
    exact_mod_cast hh
  have hs : (x*B^26)^n ≤ (4*E)^n := by
    apply (mul_le_mul_iff_left₀ hE).mp
    calc
      _ = (x^n*E)*B^(26*n) := by rw [mul_pow x (B^26) n, pow_mul B 26 n]; ring
      _ ≤ (E^n*C*(B^4)^2*μ)*B^(26*n) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hB.le _)
      _ = E^n*(B^4)^2*(C*(μ*B^(26*n))) := by ring
      _ ≤ E^n*(B^4)^2*((4:ℝ)^n*W) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hCn hm (mul_nonneg hμ (pow_nonneg hB.le _)) (by positivity))
          (mul_nonneg (pow_nonneg hE.le _) (sq_nonneg _))
      _ = _ := by
        rw [mul_pow (4:ℝ) E n, show (B^4)^2 = B^8 from (pow_mul B 4 2).symm]
        change E^n*B^8*((4:ℝ)^n*W) = ((4:ℝ)^n*E^n)*(W*B^8)
        ring
  have hr : x*B^26 ≤ 4*E :=
    (pow_le_pow_iff_left₀ (mul_nonneg hx (pow_nonneg hB.le _))
      (mul_nonneg (by positivity) hE.le) (by omega : n ≠ 0)).mp hs
  apply (le_div_iff₀ (pow_pos hB 18)).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos hB 8)).mp
  calc
    _ = x*B^26 := by rw [mul_assoc, ← pow_add]
    _ ≤ 4*E := hr
    _ = _ := by unfold E W B; ring

end BPSW.MinorSaving

#check @BPSW.MinorSaving.bound
#print axioms BPSW.MinorSaving.bound
