import BPSW.WideLimit
import BPSW.TwistZero
import BPSW.TwistRegular

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.WideIdent


open BPSW.WideDiff BPSW.WideStep BPSW.WideLimit BPSW.TwistRegular
open DirichletCharacter Filter

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

theorem power (z : ℂ) (m : ℕ) :
    ‖(↑((2:ℕ)^m):ℂ) * f z (↑((2:ℕ)^m))‖ =
      Real.exp ((1-z.re)*Real.log 2)^m := by
  rw [norm_mul,Complex.norm_natCast,f,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re,← Real.exp_nat_mul]
  have h : (0:ℝ) < ↑((2:ℕ)^m) := by positivity
  conv_lhs => lhs; rw [← Real.exp_log h]
  rw [← Real.exp_add,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  congr 1
  ring

private theorem initial (χ : DirichletCharacter ℂ q) (hz : 1 < z.re) :
    Tendsto (fun m : ℕ => S χ (2^m) z) atTop (nhds (LFunction χ z)) := by
  have ht : Tendsto (fun m : ℕ => (2:ℕ)^m+1) atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.le_succ _)) tendsto_id
  refine ((BalanceWave.basic χ hz).tendsto_sum_nat.comp ht).congr' (Eventually.of_forall ?_)
  intro m
  have he : Finset.range (2^m+1) = insert 0 (Finset.Ioc 0 (2^m)) := by
    ext n
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioc]
    have hn : 0 ≤ (2:ℕ)^m := Nat.zero_le _
    omega
  rw [Function.comp_apply,he,Finset.sum_insert (by simp)]
  simp [S,BalanceWave.wave]

theorem right (hχ : χ.IsPrimitive) (hz : 1 < z.re) : F χ z = g χ z * LFunction χ z := by
  have hu : Tendsto (fun m : ℕ => (↑((2:ℕ)^m):ℂ) * f z (↑((2:ℕ)^m))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [power]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by norm_num))))
  have hv := (initial χ hz).const_mul (g χ z)
  refine tendsto_nhds_unique (tends hχ (by linarith : 1/2 < z.re)) ?_
  by_cases h : χ = 1
  · simpa only [Q,if_pos h,add_zero] using hv.add hu
  simpa only [Q,if_neg h,add_zero] using hv

private theorem conn : IsPreconnected half := by
  suffices Convex ℝ half from this.isPreconnected
  intro x hx y hy a b ha hb he
  change 1/2 < x.re at hx
  change 1/2 < y.re at hy
  change 1/2 < (a • x + b • y).re
  rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at he
    simpa [← h,he] using hy
  nlinarith only [mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hb,he]

theorem eq (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (hn : χ ≠ 1 ∨ z ≠ 1) :
    F χ z = g χ z * LFunction χ z := by
  have ht : (2:ℂ) ∈ half := by norm_num [half]
  have hw : ∀ᶠ u : ℂ in nhds 2, 1 < u.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1 < (2:ℂ).re)
  by_cases he : χ = 1
  · rw [g,if_pos he,TwistZero.principal hχ he,← G_apply (hn.resolve_left (not_not.mpr he))]
    refine (analytic hχ).eqOn_of_preconnected_of_eventuallyEq
      ((differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd op)
      conn ht ?_ hz
    filter_upwards [hw] with u hu
    change F χ u = G u
    rw [right hχ hu,g,if_pos he,TwistZero.principal hχ he,G_apply (by intro h; simp [h] at hu)]
  rw [g,if_neg he,one_mul]
  refine (analytic hχ).eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_LFunction he).differentiableOn.analyticOnNhd op) conn ht ?_ hz
  filter_upwards [hw] with u hu
  rw [right hχ hu,g,if_neg he,one_mul]

end BPSW.WideIdent

#check @BPSW.WideIdent.power
#check @BPSW.WideIdent.right
#check @BPSW.WideIdent.eq
#print axioms BPSW.WideIdent.power
#print axioms BPSW.WideIdent.right
#print axioms BPSW.WideIdent.eq
