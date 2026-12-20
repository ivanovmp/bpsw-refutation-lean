import BPSW.TerminalMoment

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalCovariance


open BPSW.TerminalTheta

noncomputable def x (n i : ℕ) : Func := fun m l => θ i m l - 1/n
noncomputable def cross (n i j : ℕ) : Func := fun m l => x n i m l * x n j m l

variable {N n i j k w m : ℕ} {l : List ℕ}

theorem centered (hm : 1 < m) (hn : 0 < n) (hl : l ∈ rows m n) :
    ∑ i ∈ Finset.range n, x n i m l = 0 := by
  unfold x
  rw [Finset.sum_sub_distrib,total hm hl,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one_div,div_self (by positivity),sub_self]

theorem equal (N w : ℕ) (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) (hik : i ≠ k) :
    μ N w n (cross n i j) = μ N w n (cross n i k) := by
  rw [← TerminalMean.swap hj hk (cross n i j)]
  refine TerminalMean.congr fun m hm l hl => ?_
  have hp := ((mem ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1)).mp hl).1
  unfold cross x θ
  have hh {v : ℕ} (hv : v < l.length) := TerminalSwap.entry (hj.trans_eq hp.symm) (hk.trans_eq hp.symm) hv
  rw [hh (hi.trans_eq hp.symm),hh (hj.trans_eq hp.symm),Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hij hik]

theorem negative (w : ℕ) (hN : 2 ≤ N) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    μ N w n (cross n i j) ≤ 0 := by
  have hz : μ N w n (fun _ _ => 0) = 0 := by
    simp [μ,SlotTelescoping.T,SlotReplace.pureSum]
  have hs : ∑ k ∈ Finset.range n, μ N w n (cross n i k) = 0 := by
    rw [← TerminalMean.sum]
    refine Eq.trans (TerminalMean.congr ?_) hz
    intro m hm l hl
    have hh := (Finset.mem_Ioc.mp hm).1
    unfold cross
    rw [← Finset.mul_sum,centered (by omega : 1 < m) (by omega : 0 < n) hl,mul_zero]
  by_contra! h
  have hp : 0 < ∑ k ∈ Finset.range n, μ N w n (cross n i k) := by
    refine Finset.sum_pos' ?_ ⟨j,Finset.mem_range.mpr hj,h⟩
    intro k hk
    by_cases he : i = k
    · subst k
      exact hz.symm.le.trans (TerminalMean.mono hN (fun _ _ _ _ => mul_self_nonneg _))
    exact h.le.trans_eq (equal N w hi hj (Finset.mem_range.mp hk) hij he)
  exact (ne_of_gt hp) hs

end BPSW.TerminalCovariance

#check @BPSW.TerminalCovariance.centered
#check @BPSW.TerminalCovariance.equal
#check @BPSW.TerminalCovariance.negative
#print axioms BPSW.TerminalCovariance.centered
#print axioms BPSW.TerminalCovariance.equal
#print axioms BPSW.TerminalCovariance.negative
