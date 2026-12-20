import BPSW.MomentGrid

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentRound


open BPSW.MomentGrid BPSW.DyadPhase
variable {k r n : ℕ}

theorem phase_error (c : ℕ → ℝ) (hn : n ≤ 2^r) :
    |phase k c n - phase k (rounded k r c) n| ≤ (k:ℝ)*(1/(2:ℝ)^(2*k)) := by
  rw [phase,phase,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun _ => 1/(2:ℝ)^(2*k)) ?_).trans_eq ?_)
  · intro j _
    let M := size k r j
    have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have h₁ : 0 ≤ c j - rounded k r c j := by
      rw [sub_nonneg,rounded]
      exact (div_le_iff₀ hm).mpr ((Int.floor_le _).trans_eq (mul_comm _ _))
    have h₂ : c j - rounded k r c j ≤ 1/(M:ℝ) := by
      rw [rounded,sub_le_iff_le_add,← add_div,le_div_iff₀ hm]
      linarith only [Int.lt_floor_add_one ((M:ℝ)*c j)]
    rw [← sub_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^j)]
    refine (mul_le_mul h₂ (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) j)
      (by positivity) (by positivity)).trans_eq ?_
    unfold M size
    push_cast
    field_simp
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]

theorem large (c : ℕ → ℝ) (hk : 16*k ≤ 2^k)
    (h : (↑((2:ℕ)^r):ℝ)*(1/(2:ℝ)^k) < ‖total k (2^r) c‖) :
    (2:ℝ)^r / (2:ℝ)^(k+1) ≤ ‖value (node k r c)‖ := by
  have hp : (16:ℝ)*k ≤ (2:ℝ)^k := by exact_mod_cast hk
  have he : ‖total k (2^r) c - value (node k r c)‖ ≤ (2:ℝ)^r/(2:ℝ)^(k+1) := by
    rw [MomentGrid.eval,total,total,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn =>
      (ArcLipschitz.phase _ _).trans (mul_le_mul_of_nonneg_left
        (phase_error c (Finset.mem_Ioc.mp hn).2) (by norm_num))).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,Nat.cast_pow,Nat.cast_ofNat,
      two_mul,pow_add,pow_succ]
    field_simp
    linarith
  have hu := norm_add_le (total k (2^r) c - value (node k r c)) (value (node k r c))
  rw [sub_add_cancel] at hu
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_one_div] at h
  have hh : (2:ℝ)^r / (2:ℝ)^k = 2*((2:ℝ)^r/(2:ℝ)^(k+1)) := by rw [pow_succ]; field_simp
  linarith only [hu,hh,h,he]

end BPSW.MomentRound

#check @BPSW.MomentRound.phase_error
#check @BPSW.MomentRound.large
#print axioms BPSW.MomentRound.phase_error
#print axioms BPSW.MomentRound.large
