import BPSW.PoolTrim
import BPSW.PoolCoins
import BPSW.MasterCrt

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.HitPool BPSW.PoolCoins BPSW.PoolCosts BPSW.PoolTrim

namespace BPSW.PoolTransfer

variable {ι : Type*} {U W : Finset ι} {w : ι → Finset ℕ}
    {v : ↥U → Finset ℕ}

private theorem nonneg (w : ι → Finset ℕ) (i j : ι) : 0 ≤ common w i j :=
  Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem restrict (hu : U ⊆ W) (f : ι → ι → ℝ) (g : ↥U → ↥U → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (h : ∀ i j, g i j ≤ f i.val j.val) :
    (∑ i, ∑ j, g i j) ≤ ∑ i ∈ W, ∑ j ∈ W, f i j := by
  calc
    _ ≤ ∑ i : ↥U, ∑ j : ↥U, f i.val j.val :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = ∑ i ∈ U, ∑ j ∈ U, f i j := by
      rw [← Finset.sum_coe_sort U (fun i => ∑ j ∈ U, f i j)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort _ _
    _ ≤ ∑ i ∈ U, ∑ j ∈ W, f i j := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => hf i j)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hu
      (fun i _ _ => Finset.sum_nonneg fun j _ => hf i j)

theorem overlap_le (hu : U ⊆ W) (hs : ∀ i, v i ⊆ w i.val)
    (hp : ∀ i ∈ W, ∀ r ∈ w i, 0 < r) :
    overlap Finset.univ v ≤ weight W w := by
  refine le_trans ?_ (restrict hu (common w) (common v) (nonneg w) ?_)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (fun j _ => Finset.mem_univ j) (fun j _ _ => nonneg v i j)
  · intro i j
    have hh := Finset.inter_subset_inter (hs i) (hs j)
    unfold common
    refine Finset.prod_le_prod_of_subset_of_one_le hh (fun _ _ => Nat.cast_nonneg _) ?_
    exact fun r hr _ => by exact_mod_cast hp _ (hu i.property) r (Finset.mem_inter.mp hr).1

theorem kernel_nonneg (r s : ℕ) : 0 ≤ kernel r s := by
  unfold kernel
  rcases Nat.eq_zero_or_pos (Nat.gcd (r-1) (s-1)) with hh|hh
  · simp [hh]
  exact Real.log_nonneg (by exact_mod_cast hh)

theorem energy_le (hu : U ⊆ W) (hs : ∀ i, v i ⊆ w i.val) :
    energy Finset.univ v ≤ energy W w := by
  unfold energy
  refine restrict hu _ _ (fun i j => Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun s _ => kernel_nonneg r s) ?_
  intro i j
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (hs i)
    (fun r _ _ => Finset.sum_nonneg fun s _ => kernel_nonneg r s))
  exact Finset.sum_le_sum fun r _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (hs j) (fun s _ _ => kernel_nonneg r s)

private theorem mem {r : ℕ} {i : ι} : i ∈ HitSpread.fibre w U r ↔ i ∈ U ∧ r ∈ w i := by
  simp only [HitSpread.fibre,Finset.mem_filter]

theorem links_le (hs : ∀ i, v i ⊆ w i.val) (r : ℕ) :
    links Finset.univ v r ≤ links U w r := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro i hi
    exact mem.mpr ⟨i.property,hs i (mem.mp hi).2⟩
  · exact Subtype.val_injective.injOn

theorem product {R T : Finset ℕ} (ht : T ⊆ R) {l a : ℝ} (hl : 0 < l)
    (hu : ∀ r ∈ R, l ≤ r) (ha : 0 ≤ a)
    (h : a * (∏ r ∈ R, (r:ℝ)) ≤ l^R.card) :
    a * (∏ r ∈ T, (r:ℝ)) ≤ l^T.card := by
  have he : (∏ r ∈ T, (r:ℝ)/l) ≤ ∏ r ∈ R, (r:ℝ)/l :=
    Finset.prod_le_prod_of_subset_of_one_le ht (fun _ _ => by positivity)
      (fun r hr _ => (one_le_div hl).mpr (hu r hr))
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,Finset.prod_const,Finset.prod_const] at he
  have hh := mul_le_mul_of_nonneg_left he ha
  rw [← mul_div_assoc,← mul_div_assoc] at hh
  exact (div_le_one (by positivity)).mp (hh.trans ((div_le_one (by positivity)).mpr h))

end BPSW.PoolTransfer

#check @BPSW.PoolTransfer.restrict
#check @BPSW.PoolTransfer.overlap_le
#check @BPSW.PoolTransfer.kernel_nonneg
#check @BPSW.PoolTransfer.energy_le
#check @BPSW.PoolTransfer.links_le
#check @BPSW.PoolTransfer.product
#print axioms BPSW.PoolTransfer.restrict
#print axioms BPSW.PoolTransfer.overlap_le
#print axioms BPSW.PoolTransfer.kernel_nonneg
#print axioms BPSW.PoolTransfer.energy_le
#print axioms BPSW.PoolTransfer.links_le
#print axioms BPSW.PoolTransfer.product
