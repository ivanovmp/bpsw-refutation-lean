import BPSW.HitSpread

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.HitMoment BPSW.HitSpread

namespace BPSW.HitOverlap

variable {ι β : Type*}

theorem pairs (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    spread M labels I p = ∑ i ∈ I, ∑ j ∈ I, ((labels i ∩ labels j).card : ℝ) *
      (∏ r ∈ labels i ∪ labels j, p r) := by
  let f (i j : ι) := ∏ r ∈ labels i ∪ labels j, p r
  let g (i j : ι) (r : β) := if r ∈ labels i then if r ∈ labels j then f i j else 0 else 0
  have he : spread M labels I p = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ M, g i j r := by
    unfold spread
    simp_rw [second,fibre,Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ labels i <;> simp [g,f,hr]
  rw [he]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  have hi' : M.filter (fun r => r ∈ labels i) = labels i := by
    ext r
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun hr => h i hi hr)
  unfold g
  rw [← Finset.sum_filter,hi',← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hi'' : (labels i).filter (fun r => r ∈ labels j) = labels i ∩ labels j := by
    ext r
    simp
  rw [hi'']

noncomputable def term (labels : ι → Finset β) (p : β → ℝ) (i j : ι) : ℝ :=
  ((labels i ∩ labels j).card : ℝ) / (∏ r ∈ labels i ∩ labels j, p r)

theorem spread_le (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) {ρ : ℝ} (hρ : 0 < ρ)
    (hm : ∀ i ∈ I, (∏ r ∈ labels i, p r) = ρ) (D : ℕ) (hd : ∀ i ∈ I, (labels i).card ≤ D) :
    spread M labels I p ≤ I.card * ((D:ℝ) * ρ) +
      ρ^2 * ∑ i ∈ I, ∑ j ∈ I.erase i, term labels p i j := by
  have hc : I.card * ((D:ℝ) * ρ) = ∑ _i ∈ I, (D:ℝ) * ρ := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [pairs M I labels p h,hc,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.add_sum_erase _ _ hi,Finset.inter_self,Finset.union_self,hm i hi,Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i hi)) hρ.le) ?_
  refine Finset.sum_le_sum fun j hj => le_of_eq ?_
  have hp : (∏ r ∈ labels i ∪ labels j, p r) * (∏ r ∈ labels i ∩ labels j, p r) = ρ ^ 2 := by
    rw [Finset.prod_union_inter,hm i hi,hm j (Finset.mem_of_mem_erase hj),pow_two]
  have hn := right_ne_zero_of_mul (hp.trans_ne (pow_ne_zero _ hρ.ne'))
  rw [term,← hp,mul_assoc,mul_div_cancel₀ _ hn,mul_comm]

end BPSW.HitOverlap

#check @BPSW.HitOverlap.pairs
#check @BPSW.HitOverlap.spread_le
#print axioms BPSW.HitOverlap.pairs
#print axioms BPSW.HitOverlap.spread_le
