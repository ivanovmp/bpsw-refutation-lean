import BPSW.WideDyad
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.WideLimit


open BPSW.WideDyad BPSW.WideDiff Filter

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

def half := {z : ℂ | 1/2 < z.re}

theorem op : IsOpen half := isOpen_lt continuous_const Complex.continuous_re

noncomputable def F (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  Q χ 1 z + ∑' j, jump χ j z

theorem analytic (hχ : χ.IsPrimitive) : AnalyticOnNhd ℂ (F χ) half := by
  have hd : DifferentiableOn ℂ (F χ) half := by
    intro z hz
    let V := half ∩ {w : ℂ | ‖w‖ < ‖z‖+1}
    have hv : IsOpen V := op.inter (isOpen_lt continuous_norm continuous_const)
    have hw : z ∈ V := ⟨hz,by simp⟩
    let c := 2*(q:ℝ)*(‖z‖+2)*(2+(‖z‖+1))
    have hr := summable_geometric_of_lt_one decay.1.le (by linarith [decay.2] : ratio < 1)
    have ht : DifferentiableOn ℂ (fun w => ∑' j, jump χ j w) V := by
      refine Complex.differentiableOn_tsum_of_summable_norm (F:=jump χ) (hr.mul_left c)
        (fun j => ((WideDiff.diff χ _).sub (WideDiff.diff χ _)).differentiableOn) hv ?_
      intro j w hw'
      have hn : ‖w‖ ≤ ‖z‖+1 := le_of_lt hw'.2
      have hg : ‖g χ w‖ ≤ ‖z‖+2 := by
        unfold g
        split
        · have hs := norm_sub_le w 1
          rw [norm_one] at hs
          linarith
        rw [norm_one]
        linarith [norm_nonneg z]
      refine (dyad hχ hw'.1 j).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg decay.1.le _))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) (add_le_add le_rfl hn)
        (by positivity) (by positivity)
    exact ((WideDiff.diff χ 1 z).add (ht.differentiableAt (hv.mem_nhds hw))).differentiableWithinAt
  exact hd.analyticOnNhd op

private theorem sum (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) :
    Summable (fun j => jump χ j z) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one decay.1.le
    (by linarith [decay.2] : ratio < 1)).mul_left _) (dyad hχ hz)

omit [NeZero q] in
private theorem partial_sum (χ : DirichletCharacter ℂ q) (z : ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range m, jump χ j z = Q χ (2^m) z - Q χ 1 z := by
  simpa only [jump,pow_zero] using Finset.sum_range_sub (fun j => Q χ (2^j) z) m

theorem tends (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) :
    Tendsto (fun j : ℕ => Q χ (2^j) z) atTop (nhds (F χ z)) := by
  have h := (sum hχ hz).hasSum.tendsto_sum_nat
  have ht := h.const_add (Q χ 1 z)
  simpa only [partial_sum,add_sub_cancel,F] using ht

theorem error (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (m : ℕ) :
    ‖F χ z - Q χ (2^m) z‖ ≤ 8*(q:ℝ)*‖g χ z‖*(2+‖z‖)*ratio^m := by
  let c := 2*(q:ℝ)*‖g χ z‖*(2+‖z‖)*ratio^m
  have hp := decay.1
  have hc : 0 ≤ c := by unfold c; positivity
  have hm := (sum hχ hz).sum_add_tsum_nat_add m
  rw [partial_sum] at hm
  have he : F χ z - Q χ (2^m) z = ∑' j, jump χ (j+m) z := by
    unfold F
    rw [← hm]
    abel
  have hr := hasSum_geometric_of_lt_one decay.1.le (by linarith [decay.2] : ratio < 1)
  have he' : (1-ratio)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith [decay.2] : 0 < 1-ratio)]
    linarith [decay.2]
  rw [he]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he' hc).trans_eq (by unfold c; ring))
  exact ((summable_nat_add_iff m).mpr (sum hχ hz)).hasSum.norm_le_of_bounded
    (hr.mul_left c) (fun j => (dyad hχ hz _).trans_eq (by rw [pow_add]; unfold c; ring))

end BPSW.WideLimit

#check @BPSW.WideLimit.op
#check @BPSW.WideLimit.analytic
#check @BPSW.WideLimit.tends
#check @BPSW.WideLimit.error
#print axioms BPSW.WideLimit.op
#print axioms BPSW.WideLimit.analytic
#print axioms BPSW.WideLimit.tends
#print axioms BPSW.WideLimit.error
