import BPSW.MassConvolution
import Mathlib.NumberTheory.Chebyshev

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.TerminalHarmonic

private theorem Icc_eq_Ioc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]

private theorem sum_mangoldt (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, vonMangoldt d) ≤ 6*(N : ℝ) := by
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hLog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  calc
    _ = Chebyshev.psi (N : ℝ) := by rw [Chebyshev.psi, Nat.floor_natCast, Icc_eq_Ioc]
    _ ≤ (Real.log 4 + 4)*(N : ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : Real.log 4 + 4 ≤ (6 : ℝ)) (Nat.cast_nonneg _)

private theorem p_le_mangoldt (w p : ℕ) : MassConvolution.P w p ≤ vonMangoldt p := by
  by_cases h : p.Prime ∧ w < p
  · rw [MassConvolution.P, if_pos h, vonMangoldt_apply_prime h.1]
  · simpa only [MassConvolution.P, if_neg h] using (vonMangoldt_nonneg : 0 ≤ vonMangoldt p)

theorem raw (w N : ℕ) :
    (∑ p ∈ Finset.Icc 1 N, MassConvolution.P w p) ≤ 6*(N : ℝ) :=
  (Finset.sum_le_sum fun p _ => p_le_mangoldt w p).trans (sum_mangoldt N)

private theorem sum_logs (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, Real.log k) =
      ∑ d ∈ Finset.Icc 1 N, vonMangoldt d * (↑(N/d:ℕ):ℝ) := by
  calc
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ k then vonMangoldt d else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
      have hset : k.divisors = (Finset.Icc 1 N).filter (fun d => d ∣ k) := by
        ext d
        rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hl, (Nat.le_of_dvd hl hd).trans hh⟩, hd⟩,
          fun ⟨_, hd⟩ => ⟨hd, Nat.ne_of_gt hl⟩⟩
      rw [← Finset.sum_filter, ← hset, vonMangoldt_sum]
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if d ∣ k then vonMangoldt d else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Icc_eq_Ioc,
        Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

private theorem weighted_sum (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, vonMangoldt d * ((N:ℝ)/(d:ℝ))) ≤
      (∑ k ∈ Finset.Icc 1 N, Real.log k) + ∑ d ∈ Finset.Icc 1 N, vonMangoldt d := by
  rw [sum_logs, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdiv := (Nat.div_lt_iff_lt_mul hdpos).mp (Nat.lt_succ_self (N/d))
  have h : (N:ℝ)/(d:ℝ) ≤ (↑(N/d:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hdpos)).mpr
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le.mpr hdiv.le : (N:ℝ) ≤ (↑((N/d+1)*d:ℕ):ℝ))
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left h vonMangoldt_nonneg

theorem upper (w : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ Finset.Icc 1 N, MassConvolution.P w p / (p:ℝ)) ≤ Real.log N + 6 := by
  have hlogs : (∑ k ∈ Finset.Icc 1 N, Real.log k) ≤ (N:ℝ)*Real.log N := calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, Real.log N := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
      exact Real.log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hh)
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN)
  calc
    _ ≤ (N:ℝ) * (∑ p ∈ Finset.Icc 1 N, vonMangoldt p / (p:ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right
          (p_le_mangoldt w p) (Nat.cast_nonneg p)) (Nat.cast_nonneg N)
    _ = ∑ p ∈ Finset.Icc 1 N, vonMangoldt p * ((N:ℝ)/(p:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ _ := (weighted_sum N).trans
      ((add_le_add hlogs (sum_mangoldt N)).trans_eq (by ring))

end BPSW.TerminalHarmonic

#check @BPSW.TerminalHarmonic.upper
#check @BPSW.TerminalHarmonic.raw
#print axioms BPSW.TerminalHarmonic.upper
#print axioms BPSW.TerminalHarmonic.raw
