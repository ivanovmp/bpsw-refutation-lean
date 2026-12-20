import BPSW.SieveInterval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000

namespace BPSW.SievePeak

noncomputable def kernel (b : ℝ) (j n : ℕ) :=
  (Real.log n)^j / Real.exp (b * Real.log n)

private noncomputable def profile (b : ℝ) (j : ℕ) (x : ℝ) :=
  x^j * Real.exp (-(b*x))

private theorem kernel_eq_profile (b : ℝ) (j n : ℕ) :
    kernel b j n = profile b j (Real.log n) := by
  rw [kernel, profile, Real.exp_neg, div_eq_mul_inv]

private theorem derivative (b x : ℝ) (j : ℕ) :
    HasDerivAt (profile b (j+1))
      (x^j * Real.exp (-(b*x)) * ((j:ℝ)+1-b*x)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-(b*y))) (Real.exp (-(b*x)) * (-b)) x :=
    (hasDerivAt_const_mul (x := x) b).neg.exp
  have h := (hasDerivAt_pow (j+1) x).mul he
  change HasDerivAt (profile b (j+1)) _ x at h
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem peak {b : ℝ} (hb : 0 < b) (j U Y : ℕ) :
    BPSW.SieveInterval.Peak U Y (kernel b j) := by
  intro a n c ha han hnc _
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hAn := (Real.log_le_log_iff ha0 hn0).mpr (Nat.cast_le.mpr han)
  have hNc := (Real.log_le_log_iff hn0 hc0).mpr (Nat.cast_le.mpr hnc)
  rw [kernel_eq_profile, kernel_eq_profile, kernel_eq_profile]
  cases j with
  | zero =>
    apply (min_le_right _ _).trans
    simp only [profile, pow_zero, one_mul, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hNc hb.le
  | succ j =>
    let m := ((j : ℝ) + 1) / b
    have hm : 0 ≤ m := div_nonneg (by positivity) hb.le
    have haLog : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
    have hd : Differentiable ℝ (profile b (j+1)) := fun x =>
      (derivative b x j).differentiableAt
    have hInc : MonotoneOn (profile b (j+1)) (Set.Icc 0 m) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 m) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      obtain ⟨hx0, hxm⟩ := Set.mem_Icc.mp (interior_subset hx)
      have hxb := (le_div_iff₀ hb).mp hxm
      rw [(derivative b x j).deriv]
      exact mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.exp_pos _).le)
        (sub_nonneg.mpr (by simpa only [mul_comm b x] using hxb))
    have hDec : AntitoneOn (profile b (j+1)) (Set.Ici m) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici m) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      have hmx : m ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have hbx := (div_le_iff₀ hb).mp hmx
      rw [(derivative b x j).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg (hm.trans hmx) _) (Real.exp_pos _).le)
        (sub_nonpos.mpr (by simpa only [mul_comm b x] using hbx))
    by_cases hnm : Real.log n ≤ m
    · exact (min_le_left _ _).trans (hInc ⟨haLog,hAn.trans hnm⟩ ⟨haLog.trans hAn,hnm⟩ hAn)
    · have hmn := le_of_lt (lt_of_not_ge hnm)
      exact (min_le_right _ _).trans (hDec hmn (hmn.trans hNc) hNc)

theorem bound {b : ℝ} (hb : 0 < b) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    0 ≤ kernel b j n ∧ kernel b j n ≤ (j.factorial : ℝ) / b^j := by
  have hLog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hFactorial : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  unfold kernel
  refine ⟨div_nonneg (pow_nonneg hLog _) (Real.exp_pos _).le, ?_⟩
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hb _)).2
  have hs := Real.pow_div_factorial_le_exp (b * Real.log n) (mul_nonneg hb.le hLog) j
  rw [mul_pow, div_le_iff₀ hFactorial] at hs
  simpa only [mul_comm] using hs

end BPSW.SievePeak

#check @BPSW.SievePeak.peak
#check @BPSW.SievePeak.bound
#print axioms BPSW.SievePeak.peak
#print axioms BPSW.SievePeak.bound
