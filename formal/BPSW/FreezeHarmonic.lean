import BPSW.TerminalLists

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.SlotRows BPSW.MassConvolution

namespace BPSW.FreezeHarmonic

noncomputable def weight (h : ℝ) (w n v : ℕ) :=
  ∑ j ∈ Finset.Ico 1 n, (∑ l ∈ rows v j, (l.map (P w)).prod) / h^j

noncomputable def C (n : ℕ) : ℝ := (↑(n+1:ℕ):ℝ) * (2:ℝ)^n

theorem C_ge_one (n : ℕ) : 1 ≤ C n := by
  unfold C
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n+1 by omega))
    (one_le_pow₀ (by norm_num))

private theorem prod_nonneg (w : ℕ) (l : List ℕ) : 0 ≤ (l.map (P w)).prod := by
  refine List.prod_nonneg fun q hq => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact SlotDivisors.nonneg w p

theorem weight_nonneg {h : ℝ} (hh : 0 ≤ h) (w n v : ℕ) : 0 ≤ weight h w n v := by
  exact Finset.sum_nonneg fun j _ => div_nonneg
    (Finset.sum_nonneg fun l _ => prod_nonneg w l) (pow_nonneg hh _)

private theorem slice {x n j : ℕ} (w : ℕ) (hx : 2 ≤ x) (hh : 6*(n:ℝ) ≤ Real.log x)
    (hj : j ∈ Finset.Ico 1 n) :
    (∑ v ∈ Finset.Icc 1 x, ((∑ l ∈ rows v j, (l.map (P w)).prod) / (Real.log x)^j) / (v:ℝ))
      ≤ (2:ℝ)^n := by
  let S := ∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v j, (l.map (P w)).prod / (v:ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun l _ =>
    div_nonneg (prod_nonneg w l) (Nat.cast_nonneg v)
  have hjn : j ≤ n := (Finset.mem_Ico.mp hj).2.le
  have hp : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast (Nat.factorial_pos j)
  have hweighted : S ≤ (Real.log x + 6*j)^j := calc
    _ = 1*S := (one_mul _).symm
    _ ≤ (j.factorial:ℝ)*S := mul_le_mul_of_nonneg_right hf hS
    _ ≤ _ := TerminalLists.weighted w (by omega : 1 ≤ x) j
  have hbase : Real.log x + 6*j ≤ 2*Real.log x := by
    have hjn' : (j:ℝ) ≤ n := Nat.cast_le.mpr hjn
    linarith only [mul_le_mul_of_nonneg_left hjn' (by norm_num : (0:ℝ) ≤ 6), hh]
  calc
    _ = S / (Real.log x)^j := by
      unfold S
      rw [Finset.sum_div (Finset.Icc 1 x)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_div, div_div, div_div, mul_comm ((Real.log x)^j)]
    _ ≤ (Real.log x + 6*j)^j / (Real.log x)^j :=
      div_le_div_of_nonneg_right hweighted (pow_nonneg hp.le _)
    _ ≤ (2*Real.log x)^j / (Real.log x)^j :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (pow_nonneg hp.le _)
    _ = (2:ℝ)^j := by rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hjn

theorem bound {x : ℕ} (hx : 2 ≤ x) (w n : ℕ) (hh : 6*(n:ℝ) ≤ Real.log x) :
    (∑ v ∈ Finset.Icc 1 x, weight (Real.log x) w n v / (v:ℝ)) ≤ C n := by
  calc
    _ = ∑ v ∈ Finset.Icc 1 x, ∑ j ∈ Finset.Ico 1 n,
          ((∑ l ∈ rows v j, (l.map (P w)).prod) / (Real.log x)^j) / (v:ℝ) := by
      simp only [weight, Finset.sum_div]
    _ = ∑ j ∈ Finset.Ico 1 n, ∑ v ∈ Finset.Icc 1 x,
          ((∑ l ∈ rows v j, (l.map (P w)).prod) / (Real.log x)^j) / (v:ℝ) := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.Ico 1 n, (2:ℝ)^n := Finset.sum_le_sum fun _ hj => slice w hx hh hj
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show n-1 ≤ n+1 by omega)) (by positivity)

end BPSW.FreezeHarmonic

#check @BPSW.FreezeHarmonic.C_ge_one
#check @BPSW.FreezeHarmonic.weight_nonneg
#check @BPSW.FreezeHarmonic.bound
#print axioms BPSW.FreezeHarmonic.C_ge_one
#print axioms BPSW.FreezeHarmonic.weight_nonneg
#print axioms BPSW.FreezeHarmonic.bound
