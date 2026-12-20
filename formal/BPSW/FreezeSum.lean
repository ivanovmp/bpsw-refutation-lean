import BPSW.FreezeKernel
import BPSW.FreezeRows
import BPSW.FreezeNorm

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeSum


open BPSW.FreezeOrder BPSW.FreezeControl BPSW.FreezeKernel BPSW.ShiftTriangle

noncomputable def C (n R : ℕ) (e : ℝ) :=
  2 * FreezeNorm.C n * ((n:ℝ) * (3*A R n e))

theorem positive (n R : ℕ) (e : ℝ) : 0 ≤ C n R e := by
  have hc := FreezeNorm.C_pos n
  have ha := FreezeKernel.pos R n e
  unfold C
  positivity

variable {u v t j n R : ℕ} {l : List ℕ} {h : ℝ}

theorem control (p : ℕ) (e : ℝ) (hR : 0 < R) (hu : 0 < u) (hv : 0 < v)
    (hut : u ≤ t) (hm : 1 < u*v) (hh : 0 < h) (hb : h/2 ≤ Real.log (↑(u*v:ℕ):ℝ))
    (hj : j+1 ≤ n) (hl : l ∈ rows v j) :
    Holds (gap (u*v) (t*v)) (C n R e)
      (FreezeNorm.a h (u*v) j * row p R n e u v j l)
      (FreezeNorm.a h (t*v) j * row p R n e t v j l) := by
  have hmt := Nat.mul_le_mul_right v hut
  have ht := hu.trans_le hut
  have hlog := Real.log_le_log (show (0:ℝ) < ↑(u*v:ℕ) by positivity)
    (Nat.cast_le.mpr hmt)
  refine FreezeControl.prod (C := FreezeNorm.C n) (B := (n:ℝ) * (3*A R n e))
    ⟨FreezeNorm.bound hh hb hj,FreezeNorm.bound hh (hb.trans hlog) hj,
      FreezeNorm.lip hh hb hlog hj⟩ ?_
  have hA := FreezeKernel.pos R n e
  have hs : (∑ _i ∈ Finset.range (j+1), 3*A R n e) ≤ (n:ℝ) * (3*A R n e) := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)
  refine FreezeControl.mono ?_ (FreezeOrder.nonneg hm hmt) hs
  unfold row
  refine FreezeControl.sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  exact FreezeKernel.kernel p e hR hm hmt hj (FreezeRows.row hu hv hl hi')
    (FreezeRows.row ht hv hl hi') (fun k hk => FreezeRows.mono hv hl hi' hut hk) hi'

end BPSW.FreezeSum

#check @BPSW.FreezeSum.positive
#check @BPSW.FreezeSum.control
#print axioms BPSW.FreezeSum.positive
#print axioms BPSW.FreezeSum.control
