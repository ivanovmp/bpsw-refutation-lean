import BPSW.PoolWeighted

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue

namespace BPSW.PoolSplit

variable {X i L : ℕ} {b : Base} {w : ℕ → Finset ℕ} {g : ℕ → ℕ → ℝ} {Y H : ℝ}

def active (b : Base) (F : Finset ℕ) :=
  b.I.filter fun i => F ⊆ labels b i

def front (b : Base) (L : ℕ) :=
  b.M.powerset.filter fun F => modulus F ≤ L

noncomputable def tail (b : Base) (i L : ℕ) :=
  ∑ F ∈ (labels b i).powerset.filter (fun F => ¬modulus F ≤ L), rate b.p F / (modulus F:ℝ)

noncomputable def block (b : Base) (g : ℕ → ℕ → ℝ) (i : ℕ) (F : Finset ℕ) :=
  rate b.p F * ∑ j ∈ matchesAt b i F, g i j

theorem subset {F : Finset ℕ} : matchesAt b i F ⊆ active b F := by
  intro j hj
  obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hj
  rw [swap] at hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hl,hr.trans (sub b j i)⟩

theorem restrict {F : Finset ℕ} (h : i ∉ active b F) (hi : i ∈ b.I) :
    block b g i F = 0 := by
  have he : matchesAt b i F = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
    exact h (Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp hj).2.trans (sub b i j)⟩)
  simp [block,he]

theorem short (hf : Fair b) (hg : ∀ i j, 0 ≤ g i j) :
    (∑ i ∈ b.I, ∑ F ∈ front b L, block b g i F) ≤
    ∑ F ∈ front b L, rate b.p F * full (active b F) g := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun F hF => ?_
  have hsub : active b F ⊆ b.I := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub (f := fun i => block b g i F) (fun _ hi he => restrict he hi)]
  have he := nonneg b hf (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
  unfold full
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg subset (fun j _ _ => hg i j)) he

theorem long (s : Data b w X) (hi : i ∈ b.I) (hy : 0 ≤ Y)
    (hu : ∀ i ∈ b.I, ∀ j ∈ b.I, g i j ≤ Y) (ht : tail b i L ≤ H) :
    (∑ F ∈ (labels b i).powerset.filter (fun F => ¬modulus F ≤ L), block b g i F) ≤
      X * Y * H := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (X:ℝ) * Y))
  rw [tail,Finset.mul_sum]
  refine Finset.sum_le_sum fun F hF => ?_
  have h := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
  have he := nonneg b s.fair (h.trans (small hi))
  have hh : (∑ j ∈ matchesAt b i F, g i j) ≤ (X:ℝ)/modulus F * Y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (plain s hi h) hy)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => hu i hi j
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1)
  exact (mul_le_mul_of_nonneg_left hh he).trans_eq (by ring)

theorem split (s : Data b w X) (hy : 0 ≤ Y)
    (hg : ∀ i j, 0 ≤ g i j) (hu : ∀ i ∈ b.I, ∀ j ∈ b.I, g i j ≤ Y)
    (ht : ∀ i ∈ b.I, tail b i L ≤ H) :
    cost (draw b) g ≤ (b.I.card:ℝ) * (Y/b.ρ + X*Y*H) +
      ∑ F ∈ front b L, rate b.p F * full (active b F) g := by
  refine le_trans ?_ (add_le_add le_rfl (short s.fair hg))
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  change (∑ j ∈ b.I, g i j / shared (draw b) i j) ≤ _
  rw [row b s.fair hi]
  have hsub : (labels b i).powerset.filter (fun F => modulus F ≤ L) ⊆ front b L :=
    Finset.filter_subset_filter _ (Finset.powerset_mono.mpr (small hi))
  have he : (∑ F ∈ (labels b i).powerset.filter (fun F => modulus F ≤ L), block b g i F) =
      ∑ F ∈ front b L, block b g i F := by
    refine Finset.sum_subset hsub fun F hF h => restrict ?_ hi
    intro ha
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.mem_filter.mp ha).2,
      (Finset.mem_filter.mp hF).2⟩)
  have hc := Finset.sum_filter_add_sum_filter_not (labels b i).powerset
    (fun F => modulus F ≤ L) (block b g i)
  rw [he] at hc
  change g i i / b.ρ + (∑ F ∈ (labels b i).powerset, block b g i F) ≤ _
  rw [← hc,add_comm (∑ F ∈ front b L, block b g i F),← add_assoc]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right (hu i hi i hi) b.pos.le)
    (long s hi hy hu (ht i hi))) le_rfl

end BPSW.PoolSplit

#check @BPSW.PoolSplit.subset
#check @BPSW.PoolSplit.restrict
#check @BPSW.PoolSplit.short
#check @BPSW.PoolSplit.long
#check @BPSW.PoolSplit.split
#print axioms BPSW.PoolSplit.subset
#print axioms BPSW.PoolSplit.restrict
#print axioms BPSW.PoolSplit.short
#print axioms BPSW.PoolSplit.long
#print axioms BPSW.PoolSplit.split
