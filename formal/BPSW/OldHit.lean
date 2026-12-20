import BPSW.OldPrescription
import BPSW.OldQuotient

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldHit

open JointBernoulli OldPrescription OldQuotient OldBernoulliClass

variable {ι G : Type*} [CommGroup G] [Fintype G]

/-- Fix one represented class before the later group and the physical
target are known. Any compatible later target is either attained by a
nonempty set of distinct indices or has a near character detecting
a kernel element. The two errors pay for the empty set and all
characters not induced from the quotient. -/
theorem hit_or_near (B : Finset ι) (p : ℝ) (b : ι → G) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (L : ℕ) {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1) :
    ∃ (g : G) (t : ℕ), (∃ J ⊆ B, (∏ i ∈ J, b i) = g) ∧ 2 ^ t ≤ Fintype.card G ∧
      ∀ (H : Type) [CommGroup H] [Fintype H] (D : ℝ), 0 < D →
        (B.card : ℝ) * (2*p*Fintype.card H) ≤ D/4 →
        (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1/4 → (∀ h : H, h ^ L = 1) →
      ∀ (V : Type) [CommGroup V] [Fintype V] (π : V →* G × H), Function.Surjective π →
      ∀ (u : ι → V) (y : V) (E : ℝ), (∀ i ∈ B, (π (u i)).1 = b i) → π y = (g^L, 1) →
        (Fintype.card V : ℝ) *
          ((1-q)^B.card + Real.exp (-(q*(1-q)*E)/2)) <
        (Fintype.card (G × H) : ℝ) * ((1-q)^t *
          (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L) →
        (∃ J ⊆ B, J.Nonempty ∧ (∏ i ∈ J, u i) = y) ∨
        ∃ χ : AddChar (Additive V) ℂ,
          (∑ i ∈ B, ‖1 - χ (Additive.ofMul (u i))‖ ^ 2) < E ∧
          ∃ x : V, π x = 1 ∧ χ (Additive.ofMul x) ≠ 1 := by
  obtain ⟨A, g, ha, hc, ⟨J, hJ, hprod⟩, hμ⟩ := exists_prescription B p b hp hp1 L
  refine ⟨g, (B \ A).card, ⟨J, hJ.trans ha, hprod⟩, hc, ?_⟩
  intro H _ _ D hD hs hx he V _ _ π hπ u y E hu hy hgap
  let v (i : ι) := (π (u i)).2
  have hm := hμ H v D hD hs hx he
  rw [← heq] at hm
  have hf : B.powerset.filter (fun K => (∏ i ∈ K, (b i, v i)) = (g ^ L, 1)) =
      B.powerset.filter (fun K => (∏ i ∈ K, π (u i)) = π y) := by
    ext K
    rw [Finset.mem_filter, Finset.mem_filter, hy]
    refine and_congr_right fun hK => ?_
    have hprod' : (∏ i ∈ K, (b i, v i)) = ∏ i ∈ K, π (u i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← hu i (Finset.mem_powerset.mp hK hi)]
    rw [hprod']
  unfold mass at hm
  by_cases hit : ∃ K ⊆ B, K.Nonempty ∧ (∏ i ∈ K, u i) = y
  · exact Or.inl hit
  right
  obtain ⟨χ, hχ, hker⟩ := obstruction π hπ B (fun _ => q) u y (q*(1-q)*E)
    (fun _ _ => ⟨hq.le, hq1.le⟩) hit (by
      rw [Finset.prod_const]
      refine hgap.trans_le (mul_le_mul_of_nonneg_left (le_trans hm ?_) (Nat.cast_nonneg _))
      refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
      refine Eq.trans ?_ (Eq.trans hf ?_) <;> ext <;> simp)
  unfold bernoulliEnergy at hχ
  rw [← Finset.mul_sum] at hχ
  exact ⟨χ, lt_of_mul_lt_mul_left hχ (mul_nonneg hq.le (sub_nonneg.mpr hq1.le)), hker⟩

end BPSW.OldHit

#check @BPSW.OldHit.hit_or_near
#print axioms BPSW.OldHit.hit_or_near
