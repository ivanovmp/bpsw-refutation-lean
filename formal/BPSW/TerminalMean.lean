import BPSW.TerminalTail
import BPSW.TerminalSwap

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MassBox BPSW.SlotTelescoping
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalMean


abbrev Func := ℕ → List ℕ → ℝ

noncomputable def μ (N w n : ℕ) (f : Func) :=
  scale N * ∑ m ∈ Finset.Ioc N (2*N), T (P w) m n (f m)

variable {N w n : ℕ} {f g : Func}

theorem mono (hn : 2 ≤ N)
    (h : ∀ m ∈ Finset.Ioc N (2*N), ∀ l ∈ rows m n, f m l ≤ g m l) :
    μ N w n f ≤ μ N w n g := by
  have hs : 0 ≤ scale N := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) hs
  have he := (Finset.mem_Ioc.mp hm).1
  have hl := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : (1:ℝ) < m)
  have ht : 0 ≤ SlotTelescoping.norm m n := by unfold SlotTelescoping.norm; positivity
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l hh =>
    mul_le_mul_of_nonneg_left (h m hm l hh) (TerminalTail.prod_pos _ _)) ht

theorem congr (h : ∀ m ∈ Finset.Ioc N (2*N), ∀ l ∈ rows m n, f m l = g m l) :
    μ N w n f = μ N w n g := by
  unfold μ T pureSum
  exact congrArg (scale N * ·) (Finset.sum_congr rfl fun m hm =>
    congrArg (· * SlotTelescoping.norm m n) (Finset.sum_congr rfl fun l hl => by rw [h m hm l hl]))

theorem add (N w n : ℕ) (f g : Func) :
    μ N w n (fun m l => f m l + g m l) = μ N w n f + μ N w n g := by
  simp only [μ,T,pureSum,mul_add,Finset.sum_add_distrib,add_mul]

theorem mul (N w n : ℕ) (a : ℝ) (f : Func) :
    μ N w n (fun m l => a * f m l) = a * μ N w n f := by
  rw [μ,μ,mul_left_comm a,Finset.mul_sum _ _ a]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T,T,← mul_assoc,pureSum,pureSum,Finset.mul_sum]
  exact congrArg (· * SlotTelescoping.norm i n) (Finset.sum_congr rfl fun l _ =>
    mul_left_comm _ a _)

theorem sum {α : Type*} (N w n : ℕ) (s : Finset α) (h : α → Func) :
    μ N w n (fun m l => ∑ i ∈ s, h i m l) = ∑ i ∈ s, μ N w n (h i) := by
  induction s using Finset.induction_on with
  | empty => simp [μ,T,pureSum]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [add,ih]

theorem swap {i j : ℕ} (hi : i < n) (hj : j < n) (f : Func) :
    μ N w n (fun m l => f m (TerminalSwap.swap i j l)) = μ N w n f := by
  unfold μ T pureSum
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hp := (Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hm).1
  rw [TerminalSwap.sum_eq hp hi hj (P w) (f m)]

end BPSW.TerminalMean

#check @BPSW.TerminalMean.mono
#check @BPSW.TerminalMean.congr
#check @BPSW.TerminalMean.add
#check @BPSW.TerminalMean.mul
#check @BPSW.TerminalMean.sum
#check @BPSW.TerminalMean.swap
#print axioms BPSW.TerminalMean.mono
#print axioms BPSW.TerminalMean.congr
#print axioms BPSW.TerminalMean.add
#print axioms BPSW.TerminalMean.mul
#print axioms BPSW.TerminalMean.sum
#print axioms BPSW.TerminalMean.swap
