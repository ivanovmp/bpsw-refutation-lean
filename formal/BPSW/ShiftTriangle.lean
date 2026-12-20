import BPSW.ShiftKernel
import BPSW.ShiftFold

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution BPSW.SlotJoin BPSW.SlotTelescoping BPSW.SlotIndex

namespace BPSW.ShiftTriangle


open BPSW.SlotSum BPSW.MassBox BPSW.MassData BPSW.ShiftKernel

noncomputable def delta (w : ℕ) (c : ℝ) : Weight := P w - (fun i => U w i c)

noncomputable def Ktest (p R n : ℕ) (e : ℝ) (m j i : ℕ) : Test :=
  kernel n m j i (level e (SlotValue.tests p R m))

noncomputable def row (p R n : ℕ) (e : ℝ) (u v j : ℕ) (l : List ℕ) :=
  ∑ i ∈ Finset.range (j+1), Ktest p R n e (u*v) j i (TerminalSwap.swap 0 i (u::l))

noncomputable def B (N p R w n : ℕ) (e : ℝ) (u v : ℕ) :=
  Real.log (↑(2*N:ℕ):ℝ) * ∑ j ∈ Finset.Ico 1 n, SlotTelescoping.norm (u*v) (j+1) *
    ∑ l ∈ rows v j, (l.map (P w)).prod * row p R n e u v j l

noncomputable def tri (N : ℕ) (G D : Weight) (b : ℕ → Weight) :=
  (1/(N:ℝ)) * ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
    if N < u*v then G (u*v) * D u * b u v else 0

variable {n : ℕ} (p R w : ℕ) (e c : ℝ)

theorem pointwise (hn : 1 ≤ n) (m : ℕ) :
    shift p R w n e c m = ∑ j ∈ Finset.Ico 1 n, SlotTelescoping.norm m (j+1) *
      ∑ i ∈ Finset.range (j+1), marked (P w) (delta w c) m (j+1) i (Ktest p R n e m j i) := by
  rw [shift,ShiftLayer.levels _ _ _ _ _ hn]
  exact Finset.sum_congr rfl fun j hj => ShiftKernel.combine _ _ _ _ (Finset.mem_Ico.mp hj).1 _

theorem identity (hn : 1 ≤ n) (s m : ℕ) :
    centerSum s m (shift p R w n e c) =
    tri (N s m) (fun i => F s m i - center s m) (delta w c) (B (N s m) p R w n e) := by
  let G (i : ℕ) := F s m i - center s m
  let A (i j : ℕ) := G i * SlotTelescoping.norm i (j+1)
  have he (i : ℕ) : shift p R w n e c i * G i =
      ∑ j ∈ Finset.Ico 1 n, A i j *
        ∑ k ∈ Finset.range (j+1), marked (P w) (delta w c) i (j+1) k (Ktest p R n e i j k) := by
    rw [pointwise p R w e c hn,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm _ (G i),← mul_assoc]
  change scale (N s m) * (∑ i ∈ Finset.Ioc (N s m) (2*N s m), shift p R w n e c i * G i) =
    tri (N s m) G (delta w c) (B (N s m) p R w n e)
  rw [Finset.sum_congr rfl (fun i _ => he i),ShiftFold.sum,tri,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : N s m < u*v
  · rw [if_pos h,if_pos h,B,scale]
    simp only [A,mul_assoc,← Finset.mul_sum,row]
    ring
  rw [if_neg h,if_neg h,mul_zero,mul_zero]

end BPSW.ShiftTriangle

#check @BPSW.ShiftTriangle.pointwise
#check @BPSW.ShiftTriangle.identity
#print axioms BPSW.ShiftTriangle.pointwise
#print axioms BPSW.ShiftTriangle.identity
