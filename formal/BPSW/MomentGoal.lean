import BPSW.MomentRound
import BPSW.DyadFixed

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentGoal


open BPSW.MomentGrid BPSW.DyadPhase BPSW.DyadGoal

noncomputable def high (k r : ℕ) :=
  Finset.univ.filter fun x : Grid k r => (2:ℝ)^r / (2:ℝ)^(k+1) ≤ ‖value x‖

def Bound : Prop := ∀ k r : ℕ, 2^20 ≤ k → r < 2^k → (high k r).card ≤ 2^(k^10)

private theorem num {k j : ℕ} (hk : 2^20 ≤ k) (hj : k^20 ≤ j) :
    16*k ≤ 2^k ∧ k^10 + (1+j-j/20) + k ≤ j := by
  have hs : k ≤ k^10 := Nat.le_self_pow (by decide : 10 ≠ 0) _
  constructor
  · have h (n : ℕ) (hn : 16 ≤ n) : 16*n ≤ 2^n := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n _ ih => rw [pow_succ]; omega
    exact h k (by omega)
  have he : 60*k^10 ≤ j := by
    refine le_trans (Nat.mul_le_mul_right _ (show 60 ≤ k^10 by omega)) ?_
    rwa [← pow_add]
  omega

theorem reduce (h : Bound) : DyadFixed.Count := by
  intro j q r k t hk hj hj' hr hn hq hq' ht ht' _ hU
  let S := exceptional (2^j) q (2^r) k t
  let f (n : ℕ) := node k r (coeff q t n)
  obtain ⟨hl,hu⟩ := num hk hj
  have hm : ∀ n ∈ S, f n ∈ high k r := by
    intro n ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      MomentRound.large _ hl (Finset.mem_filter.mp ha).2⟩
  have hs (x : Grid k r) :
      (S.filter fun n => f n = x).card ≤ 2^(1+j-j/20) := by
    have hL : 32 ≤ (2:ℕ)^(2*k) :=
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 5 ≤ 2*k by omega))
    refine FibreCount.bound (N:=2^j) (U:=2^r) (t:=t) hn hq (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
      hL (k:=k) hq' ?_ ?_ hU rfl ?_ ?_
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht'
    · intro n h'
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h').1).1
    intro n hn' m hm'
    exact same ((Finset.mem_filter.mp hn').2.trans (Finset.mem_filter.mp hm').2.symm)
  have hc : S.card ≤ 2^(k^10 + (1+j-j/20)) := by
    rw [Finset.card_eq_sum_card_fiberwise hm,pow_add]
    refine (Finset.sum_le_sum (fun x _ => hs x)).trans ?_
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h k r hk (hr.trans_lt hj'))
  have hh : S.card * 2^k ≤ 2^j :=
    (Nat.mul_le_mul_right _ hc).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) hu)
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  exact_mod_cast hh

theorem not_correct_ss (h : Bound) (hm : SignedGoal.Minor) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  DyadFixed.not_correct_ss (reduce h) hm

end BPSW.MomentGoal

#check @BPSW.MomentGoal.reduce
#check @BPSW.MomentGoal.not_correct_ss
#print axioms BPSW.MomentGoal.reduce
#print axioms BPSW.MomentGoal.not_correct_ss
