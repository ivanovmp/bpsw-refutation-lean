import BPSW.PoolQuota

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.JointBernoulli BPSW.PoolSigns

namespace BPSW.PoolClass

structure Draw where
  I : Finset ℕ
  M : Finset ℕ
  B : Finset ℕ
  U : ℕ → Finset ℕ
  V : ℕ → Finset ℕ
  p : ℕ → ℝ
  ρ : ℝ
  pos : 0 < ρ
  nonempty : I.Nonempty
  hb : B ⊆ M
  hu : ∀ i ∈ I, U i ⊆ M
  hv : ∀ i ∈ I, V i ⊆ M
  hd : ∀ i ∈ I, Disjoint (V i) (U i)
  hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1
  hm : ∀ i ∈ I, mass p (U i) (V i) = ρ

variable (d : Draw)

noncomputable def hits (a : Finset ℕ) := d.I.filter fun i => ok (d.U i) (d.V i) a

noncomputable def full (I : Finset ℕ) (g : ℕ → ℕ → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ I, g i j

noncomputable def size := (d.I.card:ℝ) * d.ρ

noncomputable def shared (i j : ℕ) :=
  mass d.p (d.U i ∩ d.U j) (d.V i ∩ d.V j)

noncomputable def cost (g : ℕ → ℕ → ℝ) :=
  full d.I (fun i j => g i j / shared d i j)

theorem mem {a : Finset ℕ} {i : ℕ} :
    i ∈ hits d a ↔ i ∈ d.I ∧ ok (d.U i) (d.V i) a :=
  Finset.mem_filter

theorem size_pos : 0 < size d := mul_pos
  (Nat.cast_pos.mpr (Finset.card_pos.mpr d.nonempty)) d.pos

theorem card (a : Finset ℕ) :
    ((hits d a).card:ℝ) = ∑ i ∈ d.I, flag (d.U i) (d.V i) a := by
  simp only [flag,← Finset.sum_filter,hits,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem sum_expect (I : Finset ℕ) (f : ℕ → Finset ℕ → ℝ) :
    expectation d.M d.p (fun a => ∑ i ∈ I, f i a) =
      ∑ i ∈ I, expectation d.M d.p (f i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

theorem first : expectation d.M d.p (fun a => ((hits d a).card:ℝ)) = size d := by
  simp_rw [card]
  rw [sum_expect]
  refine Eq.trans (Finset.sum_congr rfl fun i hi =>
    (mean d.p (d.hu i hi) (d.hv i hi) (d.hd i hi)).trans (d.hm i hi)) ?_
  rw [Finset.sum_const,nsmul_eq_mul,size]

private theorem same : @Finset.instInter ℕ (fun a b => Classical.propDecidable (a=b)) =
    @Finset.instInter ℕ instDecidableEqNat :=
  congrArg (@Finset.instInter ℕ) (Subsingleton.elim _ _)

theorem quota {m : ℝ}
    (hm : ∀ i ∈ d.I, ((d.B ∩ d.U i).card:ℝ) + ∑ r ∈ d.B, d.p r ≤ m) :
    expectation d.M d.p (fun a => ((hits d a).card:ℝ)*((d.B ∩ a).card:ℝ)) ≤
      size d * m := by
  simp_rw [card,Finset.sum_mul]
  rw [sum_expect,size,mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have hq := PoolQuota.quota (d.hu i hi) (d.hv i hi) d.hb (d.hd i hi) d.hp
  rw [same] at hq
  refine hq.trans ?_
  rw [d.hm i hi]
  exact mul_le_mul_of_nonneg_left (hm i hi) d.pos.le

theorem shared_pos {i : ℕ} (hi : i ∈ d.I) (j : ℕ) : 0 < shared d i j := by
  have hh : 0 < mass d.p (d.U i) (d.V i) := (d.hm i hi).symm ▸ d.pos
  have hu : 0 ≤ ∏ r ∈ d.U i, d.p r :=
    Finset.prod_nonneg fun r hr => (d.hp r (d.hu i hi hr)).1
  have hv : 0 ≤ ∏ r ∈ d.V i, (1-d.p r) :=
    Finset.prod_nonneg fun r hr => sub_nonneg.mpr (d.hp r (d.hv i hi hr)).2
  have h1 := pos_of_mul_pos_left hh hv
  have h2 := pos_of_mul_pos_right hh hu
  refine mul_pos (Finset.prod_pos fun r hr => ?_) (Finset.prod_pos fun r hr => ?_)
  · have h := (Finset.mem_inter.mp hr).1
    exact lt_of_le_of_ne (d.hp r (d.hu i hi h)).1 fun e =>
      h1.ne' (Finset.prod_eq_zero h e.symm)
  · have h := (Finset.mem_inter.mp hr).1
    exact lt_of_le_of_ne (sub_nonneg.mpr (d.hp r (d.hv i hi h)).2) fun e =>
      h2.ne' (Finset.prod_eq_zero h e.symm)

theorem expand (a : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    full (hits d a) g = ∑ i ∈ d.I, ∑ j ∈ d.I,
      flag (d.U i) (d.V i) a * flag (d.U j) (d.V j) a * g i j := by
  unfold full hits
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ok (d.U i) (d.V i) a
  · simp [flag,hi,ite_mul]
  · simp [flag,hi]

theorem second (g : ℕ → ℕ → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
    expectation d.M d.p (fun a => full (hits d a) g) ≤ cost d g * d.ρ^2 := by
  simp_rw [expand]
  unfold cost full
  rw [sum_expect,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sum_expect,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hh := joint (d.hu i hi) (d.hv i hi) (d.hu j hj) (d.hv j hj) d.hp
  rw [same] at hh
  specialize hh (shared_pos d hi j)
  rw [d.hm i hi,d.hm j hj] at hh
  have he := mul_le_mul_of_nonneg_right hh (hg i j)
  unfold expectation at he ⊢
  rw [Finset.sum_mul] at he
  simp only [mul_assoc] at he ⊢
  refine he.trans ?_
  unfold shared
  exact le_of_eq (by ring)

end BPSW.PoolClass

#check @BPSW.PoolClass.mem
#check @BPSW.PoolClass.size_pos
#check @BPSW.PoolClass.card
#check @BPSW.PoolClass.sum_expect
#check @BPSW.PoolClass.first
#check @BPSW.PoolClass.quota
#check @BPSW.PoolClass.shared_pos
#check @BPSW.PoolClass.expand
#check @BPSW.PoolClass.second
#print axioms BPSW.PoolClass.mem
#print axioms BPSW.PoolClass.size_pos
#print axioms BPSW.PoolClass.card
#print axioms BPSW.PoolClass.sum_expect
#print axioms BPSW.PoolClass.first
#print axioms BPSW.PoolClass.quota
#print axioms BPSW.PoolClass.shared_pos
#print axioms BPSW.PoolClass.expand
#print axioms BPSW.PoolClass.second
