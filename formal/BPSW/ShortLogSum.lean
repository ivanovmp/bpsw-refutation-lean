import BPSW.ShortSieve

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open Real BPSW.MasterCrt

namespace BPSW.ShortLogSum

theorem bound (z : ℕ) (hz : 1 ≤ z) (S : Finset ℕ) (hp : Primes S) (hs : ∀ i ∈ S, i ≤ z) :
    (∑ p ∈ S, log p * (1/(p:ℝ))) ≤ 24 * log z := by
  induction z using Nat.strong_induction_on generalizing S with
  | h z ih =>
    by_cases h : z = 1
    · have he : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun p hh => (not_lt.mpr ((hs p hh).trans_eq h)) (hp p hh).one_lt
      simp [he,h]
    let y := Nat.sqrt z
    let A := S.filter fun i => y < i
    let B := S.filter fun i => ¬ y < i
    have hy : 1 ≤ y := Nat.sqrt_pos.mpr hz
    have hlt : y < z := Nat.sqrt_lt_self (by omega)
    have ha : A ⊆ S := Finset.filter_subset _ _
    have hb : B ⊆ S := Finset.filter_subset _ _
    have hab : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
    have he : A ∪ B = S := Finset.filter_union_filter_not_eq _ _
    have hu := ShortHarmonic.bound A y hy fun i hi => ⟨hp i (ha hi),
      (Finset.mem_filter.mp hi).2,(hs i (ha hi)).trans (Nat.lt_succ_sqrt' z).le⟩
    have hlo := ih y hlt hy B (fun p h => hp p (hb h))
      (fun p h => le_of_not_gt (Finset.mem_filter.mp h).2)
    have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
    have hx : (y : ℝ)^2 ≤ z := by exact_mod_cast Nat.sqrt_le' z
    have hy2 := Real.log_le_log (by positivity) hx
    rw [Real.log_pow,Nat.cast_ofNat] at hy2
    have hhi : (∑ p ∈ A, log p * (1/(p:ℝ))) ≤ log z * 12 := by
      have hn : 0 ≤ log z := log_nonneg (by exact_mod_cast hz)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hn)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hh => mul_le_mul_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr (hp p (ha hh)).pos)
          (Nat.cast_le.mpr (hs p (ha hh)))) (by positivity)
    rw [← he,Finset.sum_union hab]
    linarith only [hhi,hlo,hy2]

end BPSW.ShortLogSum

#check @BPSW.ShortLogSum.bound
#print axioms BPSW.ShortLogSum.bound
