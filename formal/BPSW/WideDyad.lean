import BPSW.WideDiff

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.WideDyad


open BPSW.WideDiff BPSW.WideStep
variable {q M n : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

private theorem edge (hz : 1/2 < z.re) (hM : 1 ≤ M) (hn : M ≤ n) :
    ‖g χ z * B χ n * f z n‖ ≤ 2*(q:ℝ) * ‖g χ z‖ * scale M := by
  rw [norm_mul,norm_mul,mul_comm ‖g χ z‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (partial_bound χ n) (norm_nonneg _))
    (WideStep.norm hz (Nat.one_le_cast.mpr hM) (Nat.cast_le.mpr hn))
    (norm_nonneg _) (by positivity)

theorem bound (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (hM : 1 ≤ M) :
    ‖Q χ (2*M) z - Q χ M z‖ ≤ 2*(q:ℝ)*‖g χ z‖*(2+‖z‖)*scale M := by
  let W := 2*(q:ℝ)*‖g χ z‖
  have hm : M ≤ 2*M := by omega
  have h : ‖R χ (2*M) z - R χ M z‖ ≤ W*(‖z‖*scale M) := by
    rw [← Finset.sum_Ico_sub (fun n => R χ n z) hm]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n hn =>
      step hχ hz hM (Finset.mem_Ico.mp hn).1)).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*M-M=M by omega]
    unfold W
    field_simp
  have hsub : Q χ (2*M) z - Q χ M z = (R χ (2*M) z - R χ M z) +
      (g χ z*B χ (2*M)*f z (2*M:ℕ) - g χ z*B χ M*f z M) := by unfold R; ring
  rw [hsub]
  refine (norm_add_le _ _).trans ((add_le_add h ((norm_sub_le _ _).trans
    (add_le_add (edge hz hM hm) (edge hz hM le_rfl)))).trans_eq ?_)
  unfold W
  ring

noncomputable def ratio : ℝ := Real.exp (-(1/2)*Real.log 2)

theorem decay : 0 < ratio ∧ ratio ≤ 3/4 := by
  have he : ratio^2 = (1:ℝ)/2 := by
    rw [ratio,sq,← Real.exp_add,show -(1/2)*Real.log 2 + -(1/2)*Real.log 2 = -Real.log 2 by ring,
      Real.exp_neg,Real.exp_log (by norm_num),one_div]
  exact ⟨Real.exp_pos _,by nlinarith⟩

noncomputable def jump (χ : DirichletCharacter ℂ q) (j : ℕ) (z : ℂ) : ℂ :=
  Q χ (2^(j+1)) z - Q χ (2^j) z

theorem dyad (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (j : ℕ) :
    ‖jump χ j z‖ ≤ 2*(q:ℝ)*‖g χ z‖*(2+‖z‖)*ratio^j := by
  have he : scale (↑((2:ℕ)^j):ℝ) = ratio^j := by
    rw [scale,ratio,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,← Real.exp_nat_mul]
    congr 1
    ring
  rw [jump,pow_succ',← he]
  exact bound hχ hz (one_le_pow₀ (by decide))

end BPSW.WideDyad

#check @BPSW.WideDyad.bound
#check @BPSW.WideDyad.decay
#check @BPSW.WideDyad.dyad
#print axioms BPSW.WideDyad.bound
#print axioms BPSW.WideDyad.decay
#print axioms BPSW.WideDyad.dyad
