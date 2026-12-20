import BPSW.WideStep
import BPSW.BalanceWave
import BPSW.SieveInterval

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.WideDiff


open DirichletCharacter BPSW.BalanceWave BPSW.WideStep
variable {q M n : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

private theorem sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (w : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, w (i : ZMod M)) = ∑ z : ZMod M, w z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e (fun i => w (i.val : ZMod M)) w (fun _ => rfl)

private theorem partial_of_nontrivial {m : ℕ} [NeZero m]
    (f : DirichletCharacter ℂ m) (hf : f ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, f (n : ZMod m)‖ ≤ (m : ℝ) := by
  refine PeriodRemainder.partial_le (fun n => f (n : ZMod m)) m (NeZero.pos m) ?_ ?_
    (fun n => f.norm_le_one _) N
  · intro n
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · rw [sum_range_eq_sum_zmod f]
    exact MulChar.sum_eq_zero_of_ne_one hf


noncomputable def g (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  if χ = 1 then z-1 else 1

noncomputable def B (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if χ = 1 then 0 else ∑ i ∈ Finset.Ioc 0 n, χ i

noncomputable def S (χ : DirichletCharacter ℂ q) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.Ioc 0 n, wave χ z i

noncomputable def Q (χ : DirichletCharacter ℂ q) (n : ℕ) (z : ℂ) : ℂ :=
  g χ z * S χ n z + if χ = 1 then (n:ℂ)*f z n else 0

noncomputable def R (χ : DirichletCharacter ℂ q) (n : ℕ) (z : ℂ) : ℂ :=
  Q χ n z - g χ z * B χ n * f z n

theorem partial_bound (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖B χ n‖ ≤ 2*(q:ℝ) := by
  by_cases h : χ = 1
  · rw [B,if_pos h,norm_zero]
    positivity
  rw [B,if_neg h]
  exact SieveInterval.shift (fun i => χ (i : ZMod q)) (partial_of_nontrivial χ h) (Nat.zero_le n)

omit [NeZero q] in
theorem diff (χ : DirichletCharacter ℂ q) (n : ℕ) : Differentiable ℂ (Q χ n) := by
  have hs : Differentiable ℂ (S χ n) := by
    unfold S
    refine Differentiable.fun_sum fun i hi => ?_
    have h := (Finset.mem_Ioc.mp hi).1
    simp only [wave,if_neg h.ne']
    fun_prop
  by_cases h : χ = 1
  · unfold Q g
    simp only [if_pos h]
    unfold f
    fun_prop
  unfold Q g
  simp only [if_neg h,one_mul,add_zero]
  exact hs

theorem step (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (hM : 1 ≤ M) (hn : M ≤ n) :
    ‖R χ (n+1) z - R χ n z‖ ≤ 2*(q:ℝ) * ‖g χ z‖ * (‖z‖ * scale M / M) := by
  obtain ⟨hl,hu⟩ := WideStep.bounds hz (Nat.one_le_cast.mpr hM) (Nat.cast_le.mpr hn)
  have he : S χ (n+1) z = S χ n z + χ (↑(n+1 : ℕ)) * f z (↑(n+1 : ℕ)) := by
    rw [S,S,Finset.sum_Ioc_succ_top (Nat.zero_le n)]
    simp [wave,f]
  by_cases h : χ = 1
  · have hq : q = 1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp h)
    subst q
    have hc : χ (↑(n+1 : ℕ)) = 1 := by rw [Subsingleton.eq_one (↑(n+1 : ℕ) : ZMod 1),map_one]
    rw [hc,one_mul] at he
    have hid : R χ (n+1) z - R χ n z =
        (↑((n:ℝ)+1):ℂ)*f z (n+1) - (n:ℂ)*f z n + (z-1)*f z (n+1) := by
      simp only [R,Q,B,g,if_pos h,he]
      push_cast
      ring
    rw [hid,g,if_pos h,Nat.cast_one,mul_one]
    refine hu.trans ?_
    have hp : 0 ≤ scale M := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (z-1)]) (by positivity)
  have hid : R χ (n+1) z - R χ n z = B χ n * (f z n - f z (n+1)) := by
    simp only [R,Q,B,g,if_neg h,he,Finset.sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast
    ring
  rw [hid,norm_mul,g,if_neg h,norm_one,mul_one]
  exact mul_le_mul (partial_bound χ n) hl (norm_nonneg _) (by positivity)

end BPSW.WideDiff

#check @BPSW.WideDiff.partial_bound
#check @BPSW.WideDiff.diff
#check @BPSW.WideDiff.step
#print axioms BPSW.WideDiff.partial_bound
#print axioms BPSW.WideDiff.diff
#print axioms BPSW.WideDiff.step
