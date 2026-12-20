import BPSW.MinorScore
import BPSW.MinorHull

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorScoreMesh


open BPSW.MinorHull BPSW.MinorScore

theorem bound {P D : ℝ → Prop} {K : ℕ} (hP : Cuts P K) (hi : interval D)
    {x y r t : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hl : ∀ a, D a → -1 ≤ x*a-y ∧ -1 ≤ r*a-t)
    (U V : Finset ℕ)
    (hu : ∀ i, i ∈ U ↔ D (node x y i) ∧ P (node x y i))
    (hv : ∀ j, j ∈ V ↔ D (node r t j) ∧ P (node r t j))
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ U, f i) - x/r*((∑ i : Fin m, f i.val)/(m:ℝ))*(V.card:ℝ)| ≤
      ((K:ℝ)+1)*(4+2*(x/r)) := by
  obtain ⟨g,hg,hk,he⟩ := hP
  let A (i : ℕ) := g (node x y i)
  let B (i : ℕ) := g (node r t i)
  have ha : ∀ i ∈ U, A i ∈ Finset.range (K+1) :=
    fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk _))
  have hb : ∀ i ∈ V, B i ∈ Finset.range (K+1) :=
    fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk _))
  have hv' : V.card = ∑ k ∈ Finset.range (K+1), (V.filter fun j => B j = k).card := by
    simpa using (Finset.sum_fiberwise_of_maps_to hb (fun _ => (1:ℕ))).symm
  rw [← Finset.sum_fiberwise_of_maps_to ha f,hv',Nat.cast_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : ((K:ℝ)+1)*(4+2*(x/r)) = ∑ _ ∈ Finset.range (K+1), (4+2*(x/r)) := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
  rw [hsum]
  refine Finset.sum_le_sum fun k _ => ?_
  let Q := fun a => (D a ∧ P a) ∧ g a = k
  have hq : interval Q := by
    rintro a b c hab hbc ⟨⟨hda,hpa⟩,hea⟩ ⟨⟨hdc,_⟩,hec⟩
    have hgb := le_antisymm ((hg hbc).trans hec.le) (hea.ge.trans (hg hab))
    exact ⟨⟨hi _ _ _ hab hbc hda hdc,(he a b (hea.trans hgb.symm)).mp hpa⟩,hgb⟩
  exact MinorHull.bound hq hx hr (fun a h => hl a h.1.1) _ _
    (fun i => by rw [Finset.mem_filter,hu])
    (fun j => by rw [Finset.mem_filter,hv]) f m hm hf hp

end BPSW.MinorScoreMesh

#check @BPSW.MinorScoreMesh.bound
#print axioms BPSW.MinorScoreMesh.bound
