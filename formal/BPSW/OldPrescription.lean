import BPSW.OldIteration
import BPSW.OldJointClass

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldPrescription

open JointBernoulli OldUnion OldBernoulliClass OldJointClass OldIteration

variable {ι G : Type*} [CommGroup G]

private theorem nonneg_weight (B : Finset ι) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (J : Finset ι) :
    0 ≤ bernoulliWeight B (fun _ => q) J :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => hq))
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hq1))

/-- Require a draw from B to omit the complement of A. -/
theorem mass_restrict {A B : Finset ι} (h : A ⊆ B) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (b : ι → G) (g : G) : (1-q) ^ (B \ A).card * mass A q b g ≤ mass B q b g := by
  let F (S : Finset ι) := S.powerset.filter fun J => (∏ i ∈ J, b i) = g
  have hsub : F A ⊆ F B := by
    intro J hJ
    obtain ⟨hJ, hg⟩ := Finset.mem_filter.mp hJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hJ).trans h), hg⟩
  refine le_trans (b := ∑ J ∈ F A, bernoulliWeight B (fun _ => q) J) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => nonneg_weight B hq hq1 J))
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ => ?_
  have hJA := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  have he : B \ J = (B \ A) ∪ (A \ J) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have h₁ : x ∈ J → x ∈ A := @hJA x
    have h₂ : x ∈ A → x ∈ B := @h x
    tauto
  have hd : Disjoint (B \ A) (A \ J) := Finset.disjoint_left.mpr
    (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  simp only [bernoulliWeight, he, Finset.prod_union hd, Finset.prod_const]
  exact le_of_eq (mul_left_comm _ _ _)

/-- The initial class g is independent of the later group H and all
its labels. The L-th power kills that later component. -/
theorem exists_prescription [Fintype G] (B : Finset ι) (p : ℝ) (b : ι → G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) :
    ∃ (A : Finset ι) (g : G), A ⊆ B ∧
      (2 : ℕ) ^ (B \ A).card ≤ Fintype.card G ∧
      (∃ J ⊆ A, (∏ i ∈ J, b i) = g) ∧
      ∀ (H : Type) [CommGroup H] [Fintype H] (v : ι → H) (D : ℝ), 0 < D →
        (B.card : ℝ) * (2*p*Fintype.card H) ≤ D/4 →
        (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1/4 → (∀ h : H, h ^ L = 1) →
        (1 - (1 - (1-p)^L)) ^ (B \ A).card *
          (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L ≤
          mass B (1 - (1-p)^L) (fun i => (b i, v i)) (g^L, 1) := by
  obtain ⟨A, g, ha, _, hc, hl, hm⟩ := exists_maximal_mass_class B p b hp hp1
  refine ⟨A, g, ha, hc, ?_, ?_⟩
  · by_contra! h
    have hz : A.powerset.filter (fun J => (∏ i ∈ J, b i) = g) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J hJ
      exact h J (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1) (Finset.mem_filter.mp hJ).2
    rw [mass, hz, Finset.sum_empty] at hl
    exact (not_le_of_gt (by positivity)) hl
  intro K _ _ v D hD hs hx he
  obtain ⟨h, hmass, hbound⟩ := exists_joint_mass_class A p b v g hp hp1 hm
  have ht : 0 ≤ 2*p*(Fintype.card K : ℝ) := by positivity
  have hs' := (mul_le_mul_of_nonneg_right
    (show (A.card : ℝ) ≤ B.card by exact_mod_cast Finset.card_le_card ha) ht).trans hs
  have hi := power_mass A p hp hp1 (fun i => (b i, v i)) (g,h) L hD ht hs' hx (by
    intro i hi
    refine le_trans ?_ (hbound i hi)
    exact le_of_eq (Finset.sum_congr (by ext; simp) (fun _ _ => rfl)))
  rw [Prod.pow_mk, he] at hi
  have hq : 0 ≤ 1 - (1-p)^L :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self _ hp))
  have hq1 : 1 - (1-p)^L ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp1) _)
  refine le_trans ?_ (mass_restrict ha hq hq1 _ _)
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hi) (pow_nonneg (sub_nonneg.mpr hq1) _)
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)).trans hmass)
      (by norm_num)) L

end BPSW.OldPrescription

#check @BPSW.OldPrescription.mass_restrict
#print axioms BPSW.OldPrescription.mass_restrict
#check @BPSW.OldPrescription.exists_prescription
#print axioms BPSW.OldPrescription.exists_prescription
