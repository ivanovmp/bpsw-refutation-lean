import BPSW.FreezeBound
import BPSW.FreezeFloor

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeFixed


open BPSW.FreezeBound BPSW.ShiftTriangle
variable {N n R u v : ℕ}

noncomputable def beta (N p R w n : ℕ) (e : ℝ) (v : ℕ) :=
  B N p R w n e (2*N/v) v

noncomputable def budget (n R : ℕ) (e : ℝ) := FreezeHarmonic.C n * FreezeSum.C n R e

theorem mass (w R : ℕ) (e : ℝ) (hN : 2 ≤ N) (hh : 6*(n:ℝ) ≤ H N) :
    ∑ v ∈ Finset.Icc 1 (2*N), major N R w n e v / (v:ℝ) ≤ budget n R e := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (FreezeHarmonic.bound (by omega : 2 ≤ 2*N) w n hh) (FreezeSum.positive n R e))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by rw [major,H]; ring

theorem price (p w n : ℕ) (e : ℝ) (hN : 2 ≤ N) (hR : 0 < R)
    (hu : 0 < u) (hv : 0 < v) (hl : N < u*v) (hh : u*v ≤ 2*N) :
    |beta N p R w n e v| ≤ major N R w n e v ∧
    |B N p R w n e u v - beta N p R w n e v| ≤ major N R w n e v * (2/H N) := by
  obtain ⟨hut,_,_,hb,hg⟩ := FreezeFloor.bounds hN hu hv hl hh
  have hp : 0 < H N := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  have hc := coefficient (n := n) p w e hR hu hv hut (by omega) hp hb
  exact ⟨hc.right,hc.diff.trans (mul_le_mul_of_nonneg_left hg
    ((abs_nonneg _).trans hc.right))⟩

end BPSW.FreezeFixed

#check @BPSW.FreezeFixed.mass
#check @BPSW.FreezeFixed.price
#print axioms BPSW.FreezeFixed.mass
#print axioms BPSW.FreezeFixed.price
