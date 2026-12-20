import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.DyadLoss

private theorem discount {S N u j : ℕ} (hN : 1 ≤ N) (hu : 2^(u*(j+1)) ≤ N)
    (hS : S^(j+1) ≤ N^j) : (S : ℝ) ≤ N*(1/(2 : ℝ)^u) := by
  have hN₀ : (0 : ℝ) ≤ N := by exact_mod_cast (show 0 ≤ N from zero_le_one.trans hN)
  have hSR : (S : ℝ)^(j+1) ≤ (N : ℝ)^j := by exact_mod_cast hS
  have huR : (2 : ℝ)^(u*(j+1)) ≤ N := by exact_mod_cast hu
  rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) hN₀ (by omega : j+1 ≠ 0)).mp
  calc
    _ = (S : ℝ)^(j+1)*(2 : ℝ)^(u*(j+1)) := by rw [mul_pow, ← pow_mul]
    _ ≤ (N : ℝ)^j*N := mul_le_mul hSR huR (by positivity) (pow_nonneg hN₀ _)
    _ = _ := (pow_succ _ _).symm

theorem price {N q U k u : ℕ} {t : ℝ} (hN : 1 ≤ N) (hu : 2^(40*u) ≤ N)
    (hq : (q*U)^5 ≤ N^4) (hk : |t|^6 ≤ (N : ℝ)^k) :
    q*U ≤ N ∧ (↑(q*U : ℕ) : ℝ) ≤ N*(1/(2 : ℝ)^u) ∧
      |t| * ((q : ℝ)*U/N)^(k+1) ≤ 1/(2 : ℝ)^u := by
  have hqN := (Nat.pow_le_pow_iff_left (by decide : (5 : ℕ) ≠ 0)).mp
    (hq.trans (Nat.pow_le_pow_right hN (by decide : 4 ≤ 5)))
  have hu₅ : 2^(u*5) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by omega : u*5 ≤ 40*u)).trans hu
  refine ⟨hqN, discount (j := 4) hN hu₅ hq, ?_⟩
  let B : ℝ := N
  let X : ℝ := (q : ℝ)*U/B
  let E : ℝ := |t| * X^(k+1)
  have hB : 1 ≤ B := by unfold B; exact_mod_cast hN
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hX₀ : 0 ≤ X := by unfold X; positivity
  have hE₀ : 0 ≤ E := mul_nonneg (abs_nonneg _) (pow_nonneg hX₀ _)
  have hqR : ((q : ℝ)*U)^5 ≤ B^4 := by
    unfold B
    exact_mod_cast hq
  have hX : X^5 ≤ 1/B := calc
    _ = ((q : ℝ)*U)^5/B^5 := by unfold X; rw [div_pow]
    _ ≤ B^4/B^5 := div_le_div_of_nonneg_right hqR (pow_nonneg hB₀.le _)
    _ = _ := by
      rw [show B^5 = B^4*B by ring, ← div_div, div_self (pow_ne_zero _ hB₀.ne')]
  have hpow : E^30 ≤ 1/B := calc
    _ = (|t|^6)^5*(X^5)^(6*(k+1)) := by
      unfold E
      rw [mul_pow, ← pow_mul (|t|) 6 5, ← pow_mul X (k+1) 30, ← pow_mul X 5 (6*(k+1))]
      congr 2
      omega
    _ ≤ (B^k)^5*(1/B)^(6*(k+1)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hk _) (pow_le_pow_left₀ (by positivity) hX _)
        (by positivity) (by positivity)
    _ = B^(5*k)/B^(6*(k+1)) := by rw [← pow_mul, mul_comm k 5, one_div_pow, mul_one_div]
    _ ≤ B^(5*k)/B^(5*k+1) := div_le_div_of_nonneg_left (pow_nonneg hB₀.le _) (pow_pos hB₀ _)
      (pow_le_pow_right₀ hB (by omega))
    _ = _ := by rw [pow_succ, ← div_div, div_self (pow_ne_zero _ hB₀.ne')]
  change E ≤ 1/(2 : ℝ)^u
  apply (pow_le_pow_iff_left₀ hE₀ (by positivity) (by decide : (30 : ℕ) ≠ 0)).mp
  refine hpow.trans ?_
  rw [one_div_pow, ← pow_mul]
  have hu₃₀ : 2^(u*30) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by omega : u*30 ≤ 40*u)).trans hu
  exact one_div_le_one_div_of_le (by positivity) (by unfold B; exact_mod_cast hu₃₀)

theorem card {S N u : ℕ} (hN : 1 ≤ N) (hu : 2^(40*u) ≤ N) (hS : S^40 ≤ N^39) :
    (S : ℝ) ≤ N*(1/(2 : ℝ)^u) := by
  have hu' : 2^(u*40) ≤ N := by simpa only [mul_comm u 40] using hu
  exact discount (j := 39) hN hu' hS

end BPSW.DyadLoss

#check @BPSW.DyadLoss.price
#check @BPSW.DyadLoss.card
#print axioms BPSW.DyadLoss.price
#print axioms BPSW.DyadLoss.card
