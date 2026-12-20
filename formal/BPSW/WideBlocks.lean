import BPSW.WideDiff

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.WideBlocks


open BPSW.BalanceWave BPSW.WideDiff BPSW.TwistSeries
variable {b q j u a m : ℕ} {χ : DirichletCharacter ℂ q} {z : ℂ} {R : ℝ}

noncomputable def weight (σ : ℝ) (N n : ℕ) := Real.exp (σ*(Real.log N - Real.log n))

noncomputable def total (χ : DirichletCharacter ℂ q) (z : ℂ) (N : ℕ) :=
  ∑ n ∈ Finset.Ioc N (2*N), (weight z.re N n:ℂ) * χ n * spin z.im n

theorem split (χ : DirichletCharacter ℂ q) (z : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc N (2*N), wave χ z n) =
    (Real.exp (-z.re*Real.log N):ℂ)*total χ z N := by
  rw [total,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1
  simp only [wave,if_neg h.ne',weight,spin,Complex.ofReal_exp,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_sub]
  rw [show -z * ↑(Real.log n) = -↑z.re * ↑(Real.log N) +
      (↑z.re * (↑(Real.log N) - ↑(Real.log n)) +
        -↑(Real.log n) * (↑z.im * Complex.I)) by
        linear_combination -(Real.log n:ℂ) * (Complex.re_add_im z).symm,
    Complex.exp_add,Complex.exp_add]
  ring

theorem block (hz : |z.re-1| ≤ 4*R)
    (hp : Real.exp (4*R*((j:ℝ)*Real.log 2)) / (2:ℝ)^u ≤ 1/(b:ℝ)^2)
    (h : ‖total χ z (2^j)‖ ≤ 5*(↑((2:ℕ)^j):ℝ)/(2:ℝ)^u) :
    ‖∑ n ∈ Finset.Ioc (2^j) (2*2^j), wave χ z n‖ ≤ 5/(b:ℝ)^2 := by
  rw [split,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show 1-z.re ≤ 4*R by linarith [(abs_le.mp hz).1])
    (by positivity : 0 ≤ (j:ℝ)*Real.log 2))
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  calc
    _ = 5 * (Real.exp ((1-z.re)*((j:ℝ)*Real.log 2)) / (2:ℝ)^u) := by
      rw [show (1-z.re)*((j:ℝ)*Real.log 2) =
        -z.re*((j:ℝ)*Real.log 2) + (j:ℝ)*Real.log 2 by ring,Real.exp_add,
        Real.exp_nat_mul,Real.exp_log (by norm_num),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right ht
      (by positivity : 0 ≤ (2:ℝ)^u)).trans hp) (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring)

theorem bound (hb : 64 ≤ b) (ha : a ≤ m) (hm : m ≤ 5*b)
    (hz : |z.re-1| ≤ 4*R)
    (hp : ∀ j : ℕ, j ≤ 5*b → Real.exp (4*R*((j:ℝ)*Real.log 2)) / (2:ℝ)^u ≤ 1/(b:ℝ)^2)
    (h : ∀ j : ℕ, a ≤ j → j < m → ‖total χ z (2^j)‖ ≤ 5*(↑((2:ℕ)^j):ℝ)/(2:ℝ)^u) :
    ‖S χ (2^m) z‖ ≤ ‖S χ (2^a) z‖ + 1 := by
  have he (k : ℕ) (hl : a ≤ k) (hu : k ≤ m) :
      ‖S χ (2^k) z‖ ≤ ‖S χ (2^a) z‖ + k*(5/(b:ℝ)^2) := by
    induction k, hl using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ k hk ih =>
      have hnext : S χ (2^(k+1)) z =
          S χ (2^k) z + ∑ n ∈ Finset.Ioc (2^k) (2*2^k), wave χ z n := by
        rw [S,S,pow_succ',Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (by omega)]
      rw [hnext]
      refine (norm_add_le _ _).trans ((add_le_add (ih (by omega))
        (block hz (hp k (by omega)) (h k hk hu))).trans_eq ?_)
      push_cast
      ring
  refine (he m ha le_rfl).trans (add_le_add le_rfl ?_)
  have hm' : (m:ℝ) ≤ 5*(b:ℝ) := by exact_mod_cast hm
  have hb' : (64:ℝ) ≤ b := by exact_mod_cast hb
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end BPSW.WideBlocks

#check @BPSW.WideBlocks.split
#check @BPSW.WideBlocks.block
#check @BPSW.WideBlocks.bound
#print axioms BPSW.WideBlocks.split
#print axioms BPSW.WideBlocks.block
#print axioms BPSW.WideBlocks.bound
