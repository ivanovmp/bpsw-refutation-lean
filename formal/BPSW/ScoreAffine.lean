import BPSW.ShortSieve

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortRange

namespace BPSW.ScoreAffine

variable {S : Finset ℕ} {M z q : ℕ} {a : Pack S M z} {f g : ℕ → ℝ} {e : ℝ}

theorem shift (U : Family) (g : ℕ → ℝ) (q : ℕ) (b : ℝ) :
    (1-b) * eval U g - (1-g q) * eval U (Function.update g q b) =
    (g q-b) * eval U (Function.update g q 1) := by
  unfold eval
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  have h (x : ℝ) (V : Finset ℕ) (hn : q ∉ V) :
      (∏ i ∈ V, -Function.update g q x i) = ∏ i ∈ V, -g i :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (show i ≠ q by rintro rfl; exact hn hi)]
  by_cases hq : q ∈ F
  · have hh (u : ℕ → ℝ) :
        (∏ i ∈ F, -u i) = -u q * ∏ i ∈ F.erase q, -u i :=
      (Finset.mul_prod_erase _ (fun i => -u i) hq).symm
    rw [hh g,hh (Function.update g q b),hh (Function.update g q 1),
      h _ _ (Finset.notMem_erase _ _),h _ _ (Finset.notMem_erase _ _),
      Function.update_self,Function.update_self]
    ring
  rw [h _ _ hq,h _ _ hq]
  ring

theorem down (ha : Valid a) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i < 1)
    (hq : q ∈ S) {b C : ℝ} (hb : b ≤ g q) (h : eval a.U g ≤ C * model S g) :
    eval a.U (Function.update g q b) ≤ C * model S (Function.update g q b) := by
  have hh := ha (Function.update g q 1) (by
    intro i hi
    by_cases h : i = q
    · simp [h]
    rw [Function.update_of_ne h]
    exact ⟨(hg _ hi).1,(hg _ hi).2.le⟩)
  have he := mul_nonneg (sub_nonneg.mpr hb) (hh.pos.trans hh.hi)
  rw [← shift] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hg q hq).2)
  refine (sub_nonneg.mp he).trans ((mul_le_mul_of_nonneg_left h
    (sub_nonneg.mpr (hb.trans (hg q hq).2.le))).trans_eq ?_)
  have hf (u : ℕ → ℝ) :
      model S u = (1-u q) * ∏ i ∈ S.erase q, (1-u i) :=
    (Finset.mul_prod_erase _ (fun i => 1-u i) hq).symm
  have hs : (∏ i ∈ S.erase q, (1-Function.update g q b i)) =
      ∏ i ∈ S.erase q, (1-g i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hf g,hf (Function.update g q b),hs,Function.update_self]
  ring

theorem lower_coordinates (ha : Valid a) {C : ℝ} (hf : ∀ i ∈ S, 0 ≤ f i)
    (T : Finset ℕ) (ht : T ⊆ S) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i < 1)
    (hle : ∀ i ∈ S, f i ≤ g i) (hs : ∀ i ∈ S, i ∉ T → g i = f i)
    (h : eval a.U g ≤ C * model S g) : eval a.U f ≤ C * model S f := by
  induction T using Finset.induction_on generalizing g with
  | empty =>
    have he (i) (hi : i ∈ S) := hs i hi (Finset.notMem_empty _)
    have hu : eval a.U g = eval a.U f :=
      Finset.sum_congr rfl fun F hF => Finset.prod_congr rfl fun i hi => by
        rw [he i (a.iu F hF hi)]
    have hm : model S g = model S f :=
      Finset.prod_congr rfl fun i hi => by rw [he i hi]
    rwa [hu,hm] at h
  | @insert q T hq ih =>
    have hq' := ht (Finset.mem_insert_self _ _)
    refine ih (Finset.Subset.trans (Finset.subset_insert _ _) ht) ?_ ?_ ?_
      (down ha hg hq' (hle q hq') h)
    · intro i hi
      by_cases hh : i = q
      · subst i
        rw [Function.update_self]
        exact ⟨hf q hq',(hle q hq').trans_lt (hg _ hq').2⟩
      rw [Function.update_of_ne hh]
      exact hg i hi
    · intro i hi
      by_cases hh : i = q
      · simp [hh]
      rw [Function.update_of_ne hh]
      exact hle i hi
    intro i hi hn
    by_cases hh : i = q
    · simp [hh]
    rw [Function.update_of_ne hh]
    exact hs i hi (by simp [hh,hn])

theorem control (ha : Valid a) (hu : Error a g e) (he : e < 1)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i < 1)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ g i) :
    eval a.U f ≤ model S f / (1-e) := by
  have h := (controls a (ha g (fun i hi => ⟨(hg _ hi).1,(hg _ hi).2.le⟩)) hu he).2.2.2
  rw [div_eq_inv_mul] at h ⊢
  exact lower_coordinates ha (fun _ hi => (hf _ hi).1) S Finset.Subset.rfl hg
    (fun _ hi => (hf _ hi).2) (fun _ hi hn => (hn hi).elim) h

end BPSW.ScoreAffine

#check @BPSW.ScoreAffine.shift
#check @BPSW.ScoreAffine.down
#check @BPSW.ScoreAffine.lower_coordinates
#check @BPSW.ScoreAffine.control
#print axioms BPSW.ScoreAffine.shift
#print axioms BPSW.ScoreAffine.down
#print axioms BPSW.ScoreAffine.lower_coordinates
#print axioms BPSW.ScoreAffine.control
