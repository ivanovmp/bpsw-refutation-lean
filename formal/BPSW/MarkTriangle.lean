import BPSW.MarkRow

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkTriangle




open BPSW.SlotPrice BPSW.ShiftTriangle BPSW.MarkLoss BPSW.MarkInterval BPSW.PrimeMask
open BPSW.FreezeBound BPSW.FreezeFixed BPSW.SlotReplace

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z N L v p R n : ℕ} {e A η : ℝ}
variable {D G : Weight}

theorem bound (hN : 2 ≤ N) (hR : 0 < R) (hw : 1 < w) (hz : w ≤ z)
    (hl : z ≤ L) (hl' : w^2 ≤ L) (hs : S ⊆ mask 1 w)
    (hp : ∀ q ∈ S, 5 ≤ q) (hi : ∀ i ∈ I, P i ⊆ S)
    (hf : fee (H N) w z L I P S ≤ η) (he : 0 ≤ η)
    (ha : 0 ≤ A) (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hd : ∀ u, |D u| ≤ |delta w (C w) u|) (hL : ∀ u, 1 ≤ u → u ≤ L → D u = 0)
    (hh : 6*(n:ℝ) ≤ H N) :
    tri N (fun i => |G i| * (1-Z I P (i-1))) (fun u => |D u|)
      (fun _ v => |beta N p R w n e v|) ≤ 2*A*η*budget n R e := by
  let F (u v : ℕ) := if N < u*v then
    (|G (u*v)| * (1-Z I P (u*v-1))) * |D u| * |beta N p R w n e v| else 0
  have hr := Finset.sum_le_sum (s := Finset.Icc 1 (2*N)) (fun v hv =>
    MarkRow.bound (p := p) (e := e) (n := n) hN hR hw hz hl hl' hs hp hi hf he ha hg hd hL hv)
  rw [← Finset.mul_sum] at hr
  rw [tri, TerminalRows.flip (2*N) F]
  have hn : 0 < N := by omega
  refine (mul_le_mul_of_nonneg_left (hr.trans
    (mul_le_mul_of_nonneg_left (mass w R e hN hh) (by positivity)))
    (by positivity : 0 ≤ 1/(N:ℝ))).trans_eq ?_
  push_cast
  field_simp

end BPSW.MarkTriangle

#check @BPSW.MarkTriangle.bound
#print axioms BPSW.MarkTriangle.bound
