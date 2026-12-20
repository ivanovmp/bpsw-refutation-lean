import BPSW.FreezeSum
import BPSW.FreezeHarmonic

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeBound


open BPSW.FreezeOrder BPSW.FreezeControl BPSW.ShiftTriangle BPSW.MassConvolution

noncomputable def H (N : ℕ) := Real.log (↑(2*N:ℕ):ℝ)
noncomputable def major (N R w n : ℕ) (e : ℝ) (v : ℕ) :=
  FreezeHarmonic.weight (H N) w n v * FreezeSum.C n R e

variable {N u v t n R : ℕ}

theorem rewriteB (p R w n : ℕ) (e : ℝ) (u v : ℕ) (hh : 0 < H N) :
    B N p R w n e u v =
      ∑ j ∈ Finset.Ico 1 n, ∑ l ∈ rows v j, ((l.map (P w)).prod / (H N)^j) *
        (FreezeNorm.a (H N) (u*v) j * row p R n e u v j l) := by
  rw [B,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [FreezeNorm.a,pow_succ]
  unfold H at *
  field_simp

theorem coefficient (p w : ℕ) (e : ℝ) (hR : 0 < R) (hu : 0 < u) (hv : 0 < v)
    (hut : u ≤ t) (hm : 1 < u*v) (hh : 0 < H N) (hb : H N/2 ≤ Real.log (↑(u*v:ℕ):ℝ)) :
    Holds (gap (u*v) (t*v)) (major N R w n e v)
      (B N p R w n e u v) (B N p R w n e t v) := by
  rw [rewriteB _ _ _ _ _ _ _ hh,rewriteB _ _ _ _ _ _ _ hh,major,
    FreezeHarmonic.weight,Finset.sum_mul]
  refine FreezeControl.sum fun j hj => ?_
  rw [Finset.sum_div,Finset.sum_mul]
  refine FreezeControl.sum fun l hl => ?_
  exact FreezeControl.scale (FreezeSum.control p e hR hu hv hut hm hh hb
    (Finset.mem_Ico.mp hj).2 hl)
    (div_nonneg (TerminalTail.prod_pos _ _) (by positivity))

end BPSW.FreezeBound

#check @BPSW.FreezeBound.rewriteB
#check @BPSW.FreezeBound.coefficient
#print axioms BPSW.FreezeBound.rewriteB
#print axioms BPSW.FreezeBound.coefficient
