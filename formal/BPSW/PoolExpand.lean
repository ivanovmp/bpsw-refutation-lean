import BPSW.PoolPrivate

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.PoolSigns BPSW.PoolClass BPSW.PoolPrivate

namespace BPSW.PoolExpand

variable (b : Base) {i j : ℕ}

def labels (i : ℕ) := b.U i ∪ b.V i
def agree (i j : ℕ) := (b.U i ∩ b.U j) ∪ (b.V i ∩ b.V j)
noncomputable def fee (p : ℕ → ℝ) (r : ℕ) := (p r)⁻¹ - 1
noncomputable def rate (p : ℕ → ℝ) (F : Finset ℕ) := ∏ r ∈ F, fee p r

theorem sub (i j : ℕ) : agree b i j ⊆ labels b i :=
  Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left

theorem swap (i j : ℕ) : agree b i j = agree b j i := by
  unfold agree
  rw [Finset.inter_comm (b.U i),Finset.inter_comm (b.V i)]

structure Fair (b : Base) : Prop where
  pos : ∀ r ∈ b.M, 0 < b.p r
  half : ∀ i ∈ b.I, ∀ r ∈ b.V i, 1-b.p r = b.p r

theorem nonneg (h : Fair b) {F : Finset ℕ} (hF : F ⊆ b.M) : 0 ≤ rate b.p F := by
  refine Finset.prod_nonneg fun r hr => sub_nonneg.mpr ?_
  rw [← one_div]
  exact (one_le_div (h.pos r (hF hr))).mpr (b.hp r (hF hr)).2

theorem expand (h : Fair b) (hi : i ∈ b.I) (hj : j ∈ b.I) (hne : i ≠ j) :
    (shared (draw b) i j)⁻¹ = ∑ F ∈ (agree b i j).powerset, rate b.p F := by
  have he : shared (draw b) i j = ∏ r ∈ agree b i j, b.p r := by
    have hd : Disjoint (b.U i ∩ b.U j) (b.V i ∩ b.V j) :=
      (b.hd i hi).symm.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [off b hi hj hne,mass,agree,Finset.prod_union hd]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun r hr =>
      h.half i hi r (Finset.mem_inter.mp hr).1)
  rw [he,← Finset.prod_inv_distrib]
  calc
    _ = ∏ r ∈ agree b i j, (fee b.p r + 1) :=
      Finset.prod_congr rfl fun _ _ => (sub_add_cancel _ _).symm
    _ = _ := by simp only [Finset.prod_add,Finset.prod_const_one,mul_one,rate]

def matchesAt (i : ℕ) (F : Finset ℕ) :=
  (b.I.erase i).filter fun j => F ⊆ agree b i j

theorem row (h : Fair b) (hi : i ∈ b.I) (g : ℕ → ℝ) :
    (∑ j ∈ b.I, g j / shared (draw b) i j) = g i / b.ρ +
      ∑ F ∈ (labels b i).powerset, rate b.p F * ∑ j ∈ matchesAt b i F, g j := by
  rw [← Finset.add_sum_erase _ _ hi,diag b hi]
  congr 1
  simp only [matchesAt,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm (s := (labels b i).powerset)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : (labels b i).powerset.filter (fun F => F ⊆ agree b i j) =
      (agree b i j).powerset := by
    ext F
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact and_iff_right_of_imp fun hh => hh.trans (sub b i j)
  rw [div_eq_mul_inv,expand b h hi (Finset.mem_of_mem_erase hj)
    (Finset.mem_erase.mp hj).1.symm,mul_comm,Finset.sum_mul,← he,Finset.sum_filter]
  exact Finset.sum_congr rfl fun F _ => by by_cases hx : F ⊆ agree b i j <;> simp [hx]

end BPSW.PoolExpand

#check @BPSW.PoolExpand.sub
#check @BPSW.PoolExpand.swap
#check @BPSW.PoolExpand.nonneg
#check @BPSW.PoolExpand.expand
#check @BPSW.PoolExpand.row
#print axioms BPSW.PoolExpand.sub
#print axioms BPSW.PoolExpand.swap
#print axioms BPSW.PoolExpand.nonneg
#print axioms BPSW.PoolExpand.expand
#print axioms BPSW.PoolExpand.row
