import BPSW.TerminalMean

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.MassBox BPSW.MassConvolution BPSW.SlotTelescoping BPSW.TerminalMean

namespace BPSW.TerminalPair

theorem bound {N : ℕ} (hN : 2 ≤ N) (w n : ℕ) (f : Func) (g : ℕ → ℝ)
    {A : ℝ} (_hA : 0 ≤ A) (hg : ∀ i ∈ Finset.Ioc N (2*N), |g i| ≤ A) :
    scale N * (∑ i ∈ Finset.Ioc N (2*N), T (P w) i n (f i) * g i) ≤
      A * μ N w n (fun i l => |f i l|) := by
  calc
    _ = μ N w n (fun i l => f i l * g i) := by
      unfold μ
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold T SlotReplace.pureSum
      have hs : (∑ l ∈ SlotRows.rows i n, (l.map (P w)).prod * (f i l * g i)) =
          (∑ l ∈ SlotRows.rows i n, (l.map (P w)).prod * f i l) * g i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    _ ≤ μ N w n (fun i l => A * |f i l|) := by
      refine TerminalMean.mono hN fun i hi l _ => ?_
      calc
        f i l * g i ≤ |f i l * g i| := le_abs_self _
        _ = |f i l| * |g i| := abs_mul _ _
        _ ≤ |f i l| * A := mul_le_mul_of_nonneg_left (hg i hi) (abs_nonneg _)
        _ = _ := mul_comm _ _
    _ = _ := TerminalMean.mul N w n A (fun i l => |f i l|)

end BPSW.TerminalPair

#check @BPSW.TerminalPair.bound
#print axioms BPSW.TerminalPair.bound
