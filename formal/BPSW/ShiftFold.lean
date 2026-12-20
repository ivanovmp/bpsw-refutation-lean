import BPSW.ShiftRows

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotReplace

namespace BPSW.ShiftFold

theorem sum (N : ℕ) (S : Finset ℕ) (P D : Weight) (A : ℕ → Weight)
    (H : ℕ → ℕ → ℕ → Test) :
    (∑ m ∈ Finset.Ioc N (2*N), ∑ j ∈ S, A m j *
      (∑ i ∈ Finset.range (j+1), marked P D m (j+1) i (H m j i))) =
      ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
        if N < u*v then D u *
          (∑ j ∈ S, A (u*v) j *
            (∑ l ∈ rows v j, (l.map P).prod *
              (∑ i ∈ Finset.range (j+1), H (u*v) j i (TerminalSwap.swap 0 i (u::l)))))
        else 0 := by
  let L (m j i : ℕ) := A m j * marked P D m (j+1) i (H m j i)
  let B (u v j i : ℕ) :=
    ∑ l ∈ rows v j, (l.map P).prod * H (u*v) j i (TerminalSwap.swap 0 i (u::l))
  let W (u v j i : ℕ) := if N < u*v then A (u*v) j * D u * B u v j i else 0
  let I : Finset (Σ _ : ℕ, ℕ) := S.sigma (fun j => Finset.range (j+1))
  let J : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 (2*N)).sigma (fun u => Finset.Icc 1 (2*N/u))
  calc
    _ = ∑ m ∈ Finset.Ioc N (2*N), ∑ j ∈ S, ∑ i ∈ Finset.range (j+1), L m j i := by
      simp only [L, Finset.mul_sum]
    _ = ∑ j ∈ S, ∑ m ∈ Finset.Ioc N (2*N), ∑ i ∈ Finset.range (j+1), L m j i :=
      Finset.sum_comm
    _ = ∑ j ∈ S, ∑ i ∈ Finset.range (j+1), ∑ m ∈ Finset.Ioc N (2*N), L m j i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j ∈ S, ∑ i ∈ Finset.range (j+1), ∑ u ∈ Finset.Icc 1 (2*N),
        ∑ v ∈ Finset.Icc 1 (2*N/u), W u v j i := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
      exact ShiftRows.sum N j (Finset.mem_range.mp hi) P D (fun m => A m j) (fun m => H m j i)
    _ = ∑ a ∈ I, ∑ b ∈ J, W b.1 b.2 a.1 a.2 := by simp only [I, J, Finset.sum_sigma]
    _ = ∑ b ∈ J, ∑ a ∈ I, W b.1 b.2 a.1 a.2 := Finset.sum_comm
    _ = ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
        ∑ j ∈ S, ∑ i ∈ Finset.range (j+1), W u v j i := by
      simp only [I, J, Finset.sum_sigma]
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : N < u*v
      · rw [if_pos h, Finset.mul_sum S _ (D u)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [W, if_pos h]
        have hB : (∑ i ∈ Finset.range (j+1), B u v j i) =
            ∑ l ∈ rows v j, (l.map P).prod *
              (∑ i ∈ Finset.range (j+1), H (u*v) j i (TerminalSwap.swap 0 i (u::l))) := by
          unfold B
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm
        rw [← Finset.mul_sum, hB]
        ring
      · simp [W, h]

end BPSW.ShiftFold

#check @BPSW.ShiftFold.sum
#print axioms BPSW.ShiftFold.sum
