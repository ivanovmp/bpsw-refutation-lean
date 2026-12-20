import BPSW.PoolSigns

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.PoolSigns

namespace BPSW.PoolQuota

/-- Count forced labels and bound the contribution of the remaining labels
by their original marginal probabilities. -/
theorem quota {α : Type*} {M U V B : Finset α} {p : α → ℝ}
    (hu : U ⊆ M) (hv : V ⊆ M) (hb : B ⊆ M) (hd : Disjoint V U)
    (hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1) :
    expectation M p (fun a => flag U V a * ((B ∩ a).card : ℝ)) ≤
      mass p U V * (((B ∩ U).card : ℝ) + ∑ r ∈ B, p r) := by
  let indicator (r : α) (a : Finset α) : ℝ := if r ∈ a then 1 else 0
  have hCard (a : Finset α) : ((B ∩ a).card : ℝ) = ∑ r ∈ B, indicator r a := by
    have hFilter : B.filter (fun r => r ∈ a) = B ∩ a := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_inter]
    dsimp only [indicator]
    rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hFlag (r : α) (a : Finset α) : flag U V a * indicator r a = flag (insert r U) V a := by
    by_cases hr : r ∈ a <;> simp [indicator, flag, ok, Finset.insert_subset_iff, hr]
  have hMass : 0 ≤ mass p U V := by
    exact mul_nonneg (Finset.prod_nonneg fun r hr => (hp r (hu hr)).1)
      (Finset.prod_nonneg fun r hr => sub_nonneg.mpr (hp r (hv hr)).2)
  have hBound (r : α) (hr : r ∈ B) :
      expectation M p (fun a => flag U V a * indicator r a) ≤
        mass p U V * ((if r ∈ U then 1 else 0) + p r) := by
    simp_rw [hFlag]
    by_cases hrU : r ∈ U
    · rw [Finset.insert_eq_of_mem hrU, mean p hu hv hd, if_pos hrU]
      exact le_mul_of_one_le_right hMass (le_add_of_nonneg_right (hp r (hb hr)).1)
    · rw [if_neg hrU, zero_add]
      refine (mean_le (Finset.insert_subset (hb hr) hu) hv hp).trans_eq ?_
      unfold mass
      rw [Finset.prod_insert hrU]
      ring
  calc
    _ = ∑ r ∈ B, expectation M p (fun a => flag U V a * indicator r a) := by
      simp_rw [expectation, hCard, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ r ∈ B, mass p U V * ((if r ∈ U then 1 else 0) + p r) :=
      Finset.sum_le_sum hBound
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hCard U]

end BPSW.PoolQuota

#check @BPSW.PoolQuota.quota
#print axioms BPSW.PoolQuota.quota
