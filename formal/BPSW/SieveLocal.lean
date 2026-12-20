import BPSW.SieveTaylor
import BPSW.SieveInverse
import BPSW.SieveZero
import BPSW.PeriodRemainder

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open Metric DirichletCharacter BPSW.SieveZero BPSW.SieveDivide

namespace BPSW.SieveLocal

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

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a K r : ℝ}

theorem upper (hn : χ ≠ 1) (ha : 0 < a) (ha' : a ≤ 1) {z : ℂ}
    (hz : z ∈ closedBall (center a) (3/10)) : ‖LFunction χ z‖ ≤ 8*q := by
  refine SieveTaylor.upper hn (fun u v huv => SieveInterval.shift
    (fun n => χ (n : ZMod q)) (partial_of_nontrivial χ hn) huv.le) ?_
  have h : ‖center a-2‖ ≤ 1 := by
    have hh : center a - 2 = ↑(a-1:ℝ) := by unfold center; push_cast; ring
    rw [hh,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht := dist_triangle z (center a) 2
  simp only [dist_eq_norm] at ht
  linarith only [ht,h,mem_closedBall_iff_norm.mp hz]

theorem ratio (χ : DirichletCharacter ℂ q) (ha : 0 < a)
    (hk : 8*q * ‖riemannZeta (center a)‖ ≤ Real.exp K) :
    8*q ≤ Real.exp K * ‖LFunction χ (center a)‖ := by
  have hl := SieveInverse.lower χ (show 1 < 1+a by linarith)
  rw [Complex.ofReal_add,Complex.ofReal_one] at hl
  calc
    (8:ℝ)*q ≤ (8*q) * (‖LFunction χ (center a)‖ * ‖riemannZeta (center a)‖) :=
      le_mul_of_one_le_right (by positivity) hl
    _ = (8*q * ‖riemannZeta (center a)‖) * ‖LFunction χ (center a)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

theorem test (hn : χ ≠ 1) (ha : 0 < a) (ha' : a ≤ 1/100) (hK : 0 < K)
    (hk : 8*q * ‖riemannZeta (center a)‖ ≤ Real.exp K) (hsize : 4000*a*K ≤ 1) :
    Test (LFunction χ) a := by
  have hnz (z : ℂ) (hz : 1 < z.re) : LFunction χ z ≠ 0 := by
    rw [LFunction_eq_LSeries χ hz]
    exact LSeries_ne_zero_of_one_lt_re χ hz
  have hc : 1 < (center a).re := by simp [center,ha]
  refine SieveZero.test (r := 1/10) ?_ ha (by linarith) hK (ratio χ ha hk) (by linarith)
  refine ⟨by norm_num,(differentiable_LFunction hn).differentiableOn,
    fun z hz => upper hn ha (by linarith) ?_, hnz _ hc,?_⟩
  · norm_num at hz ⊢
    exact hz
  · intro z _ h
    exact (le_of_not_gt fun h' => hnz z h' h).trans hc.le

theorem moment (hn : χ ≠ 1) (hzero : ¬Near (LFunction χ) a)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 < r) (hr' : r ≤ 3/10)
    (hda : r + d ≤ a/100) (hK : 0 < K)
    (hk : 8*q * ‖riemannZeta (center d)‖ ≤ Real.exp K) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (r/2)^(m+1) :=
  SieveZero.moment hzero hd hr hda hK (differentiable_LFunction hn).differentiableOn
    (fun _ hz => (upper hn hd hd' (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hr') hz)).trans (ratio χ hd hk)) m

end BPSW.SieveLocal

#check @BPSW.SieveLocal.upper
#check @BPSW.SieveLocal.ratio
#check @BPSW.SieveLocal.test
#check @BPSW.SieveLocal.moment
#print axioms BPSW.SieveLocal.upper
#print axioms BPSW.SieveLocal.ratio
#print axioms BPSW.SieveLocal.test
#print axioms BPSW.SieveLocal.moment
