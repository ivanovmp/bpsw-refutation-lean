import BPSW.HitPool

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.PoolBilinear

/-- Summing by label multiplicity is the same as summing each index's labels. -/
theorem linear {ι : Type*} (I : Finset ι) (S : Finset ℕ) (w : ι → Finset ℕ)
    (g : ℕ → ℝ) (h : ∀ i ∈ I, w i ⊆ S) :
    (∑ r ∈ S, (HitPool.links I w r : ℝ) * g r) = ∑ i ∈ I, ∑ r ∈ w i, g r := by
  let f (i : ι) (r : ℕ) := if r ∈ w i then g r else 0
  calc
    _ = ∑ r ∈ S, ∑ i ∈ I, f i r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [HitPool.links, ← nsmul_eq_mul, ← Finset.sum_const, HitSpread.fibre, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : r ∈ w i <;> simp [f, hi]
    _ = ∑ i ∈ I, ∑ r ∈ S, f i r := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hFilter : S.filter (fun r => r ∈ w i) = w i := by
        ext r
        exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hr => h i hi hr))
      simp only [f, ← Finset.sum_filter, hFilter]

/-- Expand both label multiplicities, retaining all ordered pairs of indices. -/
theorem swap {ι : Type*} (I : Finset ι) (S : Finset ℕ) (w : ι → Finset ℕ)
    (g : ℕ → ℕ → ℝ) (h : ∀ i ∈ I, w i ⊆ S) :
    (∑ r ∈ S, ∑ s ∈ S, (HitPool.links I w r : ℝ) * (HitPool.links I w s : ℝ) * g r s) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ w i, ∑ s ∈ w j, g r s := by
  let d (r : ℕ) : ℝ := HitPool.links I w r
  change (∑ r ∈ S, ∑ s ∈ S, d r * d s * g r s) = _
  calc
    _ = ∑ r ∈ S, d r * ∑ s ∈ S, d s * g r s := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ i ∈ I, ∑ r ∈ w i, ∑ s ∈ S, d s * g r s :=
      linear I S w (fun r => ∑ s ∈ S, d s * g r s) h
    _ = ∑ i ∈ I, ∑ r ∈ w i, ∑ j ∈ I, ∑ s ∈ w j, g r s :=
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun r _ => linear I S w (g r) h
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end BPSW.PoolBilinear

#check @BPSW.PoolBilinear.linear
#check @BPSW.PoolBilinear.swap
#print axioms BPSW.PoolBilinear.linear
#print axioms BPSW.PoolBilinear.swap
