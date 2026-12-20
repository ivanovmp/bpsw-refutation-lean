import BPSW.WideBlocks
import BPSW.DiffShift

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.DyadTranslate


open BPSW.WideBlocks BPSW.TwistSeries
variable {N s q : ℕ} {σ : ℝ} {z : ℂ}

noncomputable def W (σ : ℝ) (N n : ℕ) : ℝ :=
  if n ∈ Finset.Ioc N (2*N) then weight σ N n else 0

private theorem unit (hs : 0 ≤ σ) {n : ℕ} (hn : n ∈ Finset.Ioc N (2*N)) :
    0 < weight σ N n ∧ weight σ N n ≤ 1 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
  have hp : 0 < N := by omega
  exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs
    (sub_nonpos.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hl.le))))⟩

private theorem variation_point (hs : 0 ≤ σ) (hi : s ≤ N) (n : ℕ) :
    |W σ N (n+s) - W σ N n| ≤
      (if n ∈ Finset.Ioc (N-s) N then (2:ℝ) else 0) + (W σ N n - W σ N (n+s)) := by
  unfold W
  by_cases hn : n ∈ Finset.Ioc N (2*N)
  · rw [if_pos hn,abs_of_nonpos]
    · linarith [show (0:ℝ) ≤ (if n ∈ Finset.Ioc (N-s) N then 2 else 0) by split <;> norm_num]
    apply sub_nonpos.mpr
    split
    · have hp : 0 < n := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_add_right n s))) _) hs)
    exact (unit hs hn).1.le
  rw [if_neg hn]
  split
  · next h =>
      have hh : n ∈ Finset.Ioc (N-s) N := by
        simp only [Finset.mem_Ioc] at hn h ⊢
        omega
      rw [if_pos hh,sub_zero,abs_of_pos (unit hs h).1]
      linarith [(unit hs h).2]
  split <;> norm_num

theorem variation (hs : 0 ≤ σ) (hi : s ≤ N) :
    (∑ n ∈ Finset.Ioc 0 (2*N), |W σ N (n+s) - W σ N n|) ≤ 2*(s:ℝ) := by
  have he (i : ℕ) (h : i ≤ N) :
      ∑ n ∈ Finset.Ioc 0 (2*N), W σ N (n+i) =
        ∑ n ∈ Finset.Ioc N (2*N), weight σ N n :=
    DiffShift.translate le_rfl h _
  refine (Finset.sum_le_sum (fun n _ => variation_point hs hi n)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,he s hi,show
    (∑ n ∈ Finset.Ioc 0 (2*N), W σ N n) =
    ∑ n ∈ Finset.Ioc N (2*N), weight σ N n from he 0 (Nat.zero_le _),sub_self,add_zero,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hid : (Finset.Ioc 0 (2*N)).filter (fun n => n ∈ Finset.Ioc (N-s) N) =
      Finset.Ioc (N-s) N := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    omega
  rw [hid,Nat.card_Ioc,show N-(N-s)=s by omega,mul_comm]

theorem shift (χ : DirichletCharacter ℂ q) (hs : 0 ≤ z.re) (hi : s ≤ N) (hq : q ∣ s) :
    ‖total χ z N - ∑ n ∈ Finset.Ioc N (2*N),
      (weight z.re N n:ℂ) * χ n * spin z.im (n+s)‖ ≤ 2*(s:ℝ) := by
  let F (n : ℕ) := χ n * spin z.im (n+s)
  have hχ (n : ℕ) : χ (↑(n+s : ℕ)) = χ n := by
    rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr hq,add_zero]
  have he : total χ z N = ∑ n ∈ Finset.Ioc 0 (2*N), (W z.re N (n+s):ℂ) * F n := by
    rw [total,← DiffShift.translate le_rfl hi]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [W,F,hχ,mul_assoc]
    split <;> simp
  have he' : (∑ n ∈ Finset.Ioc N (2*N), (weight z.re N n:ℂ) * χ n * spin z.im (n+s)) =
      ∑ n ∈ Finset.Ioc 0 (2*N), (W z.re N n:ℂ) * F n := by
    rw [← DiffShift.translate le_rfl (Nat.zero_le N)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [W,F,Nat.add_zero,mul_assoc]
    split <;> simp
  rw [he,he',← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (variation hs hi))
  intro n _
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (by
    unfold F
    rw [norm_mul,norm_spin,mul_one]
    exact χ.norm_le_one _)

end BPSW.DyadTranslate

#check @BPSW.DyadTranslate.variation
#check @BPSW.DyadTranslate.shift
#print axioms BPSW.DyadTranslate.variation
#print axioms BPSW.DyadTranslate.shift
