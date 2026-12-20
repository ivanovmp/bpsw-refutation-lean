import BPSW.ForcedBernoulli

set_option Elab.async false
set_option maxHeartbeats 550000
open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.PoolSigns

variable {α : Type*} {M U V S T : Finset α} {p : α → ℝ}

def ok (U V a : Finset α) := U ⊆ a ∧ Disjoint V a

noncomputable def flag (U V a : Finset α) : ℝ := if ok U V a then 1 else 0

noncomputable def mass (p : α → ℝ) (U V : Finset α) :=
  (∏ r ∈ U, p r) * (∏ r ∈ V, (1-p r))

theorem avoid (p : α → ℝ) (hv : V ⊆ M) :
    expectation M p (fun a => if Disjoint V a then 1 else 0) = ∏ r ∈ V, (1-p r) := by
  induction M using Finset.induction_on generalizing V with
  | empty =>
    have hh := Finset.subset_empty.mp hv
    simp [hh,expectation,bernoulliWeight]
  | @insert x M hx ih =>
    rw [expectation_insert hx]
    by_cases h : x ∈ V
    · have he : expectation M p (fun a => if Disjoint V a then 1 else 0) =
          ∏ r ∈ V.erase x, (1-p r) := by
        rw [← ih (Finset.subset_insert_iff.mp hv)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hh := Finset.notMem_mono (Finset.mem_powerset.mp ha) hx
        have hd : Disjoint (V.erase x) a ↔ Disjoint V a := by
          refine ⟨?_,fun hd => hd.mono_left (Finset.erase_subset _ _)⟩
          intro hd
          rw [← Finset.insert_erase h,Finset.disjoint_insert_left]
          exact ⟨hh,hd⟩
        simp only [hd]
      rw [he,← Finset.mul_prod_erase V (fun r => 1-p r) h]
      simp [Finset.disjoint_insert_right,h,expectation]
    · have he := ih ((Finset.subset_insert_iff_of_notMem h).mp hv)
      simp only [Finset.disjoint_insert_right,h,not_false_eq_true,true_and,he]
      ring

theorem mean (p : α → ℝ) (hu : U ⊆ M) (hv : V ⊆ M) (hd : Disjoint V U) :
    expectation M p (flag U V) = mass p U V := by
  have he := ForcedBernoulli.expectation_indicator M U hu p
    (fun a => if Disjoint V a then 1 else 0)
  simp only [Finset.disjoint_union_right,hd,and_true,avoid p hv] at he
  refine Eq.trans ?_ he
  apply congrArg (expectation M p)
  funext a
  by_cases h : U ⊆ a <;> simp [flag,ok,h]

theorem mean_le (hu : U ⊆ M) (hv : V ⊆ M) (hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1) :
    expectation M p (flag U V) ≤ mass p U V := by
  by_cases hd : Disjoint V U
  · exact (mean p hu hv hd).le
  have hh (a) : ¬ok U V a := fun h => hd (h.2.mono_right h.1)
  simp only [flag,hh,if_false,expectation,mul_zero,Finset.sum_const_zero]
  exact mul_nonneg (Finset.prod_nonneg fun r hr => (hp r (hu hr)).1)
    (Finset.prod_nonneg fun r hr => sub_nonneg.mpr (hp r (hv hr)).2)

theorem both (U V S T a : Finset α) :
    flag U V a * flag S T a = flag (U ∪ S) (V ∪ T) a := by
  have he : ok (U ∪ S) (V ∪ T) a ↔ ok U V a ∧ ok S T a := by
    simp only [ok,Finset.union_subset_iff,Finset.disjoint_union_left]
    tauto
  by_cases h : ok U V a <;> simp [flag,he,h]

theorem joint (hu : U ⊆ M) (hv : V ⊆ M) (hs : S ⊆ M) (ht : T ⊆ M)
    (hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1) (hm : 0 < mass p (U ∩ S) (V ∩ T)) :
    expectation M p (fun a => flag U V a * flag S T a) ≤
      mass p U V * mass p S T / mass p (U ∩ S) (V ∩ T) := by
  simp_rw [both]
  refine (mean_le (Finset.union_subset hu hs) (Finset.union_subset hv ht) hp).trans
    ((le_div_iff₀ hm).mpr (le_of_eq ?_))
  unfold mass
  rw [mul_mul_mul_comm,Finset.prod_union_inter,Finset.prod_union_inter]
  ring

end BPSW.PoolSigns

#check @BPSW.PoolSigns.avoid
#check @BPSW.PoolSigns.mean
#check @BPSW.PoolSigns.mean_le
#check @BPSW.PoolSigns.both
#check @BPSW.PoolSigns.joint
#print axioms BPSW.PoolSigns.avoid
#print axioms BPSW.PoolSigns.mean
#print axioms BPSW.PoolSigns.mean_le
#print axioms BPSW.PoolSigns.both
#print axioms BPSW.PoolSigns.joint
