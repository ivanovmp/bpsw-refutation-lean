import BPSW.TestConcentration

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.TestPacking BPSW.TestConcentration

namespace BPSW.TestRms

variable {ι β : Type*}

noncomputable def core (B : Finset ι) (z : ι → ℂ) (w : ℂ) (q : ℕ) :=
  B.filter (fun i => (q : ℝ) * ‖z i - w‖ ≤ 1 / 20)

/-- Removing points outside the test arc costs at most the scaled
second moment on the entire sample, which can include a prefix. -/
theorem loss {B C : Finset ι} (hBC : B ⊆ C) (z : ι → ℂ) (w : ℂ) (q : ℕ) :
    (B.card : ℝ) ≤ (core B z w q).card +
      400 * (q : ℝ) ^ 2 * ∑ i ∈ C, ‖z i - w‖ ^ 2 := by
  let V := B \ core B z w q
  have sub : V ⊆ C := Finset.sdiff_subset.trans hBC
  have h : (V.card : ℝ) ≤ 400 * (q : ℝ) ^ 2 * ∑ i ∈ C, ‖z i - w‖ ^ 2 := by
    calc
      _ = ∑ _ ∈ V, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ V, 400 * (q : ℝ) ^ 2 * ‖z i - w‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hi
        have hbad : 1 / 20 ≤ (q : ℝ) * ‖z i - w‖ :=
          le_of_not_ge (fun he => hn (Finset.mem_filter.mpr ⟨hb,he⟩))
        have hh := pow_le_pow_left₀ (by norm_num) hbad 2
        linarith only [hh]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
  have hsize : V.card + (core B z w q).card = B.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [← hsize, Nat.cast_add, add_comm]
  exact add_le_add le_rfl h

variable [Fintype ι]

/-- A fixed word cannot give concentrated values on many admissible samples.
Each draw may choose its own deletion, surviving main set B, total set C
and center w. The marginal bound concerns the original undamaged law. -/
theorem rare (M : Finset β) (p : β → ℝ) (labels : ι → Finset β)
    (E : Finset (Finset β)) (B C : Finset β → Finset ι) (w : Finset β → ℂ)
    (hE : E ⊆ M.powerset) (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (hBC : ∀ a ∈ E, B a ⊆ C a)
    (hind : ∀ a ∈ E, ∀ i ∈ B a, labels i ⊆ a)
    {ρ R : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (hmarg : ∀ a ∈ E, ∀ i ∈ B a, (∏ r ∈ labels i, p r) = ρ)
    {D L : ℕ} (hD : ∀ a ∈ E, ∀ i ∈ B a, (labels i).card ≤ D)
    (hL : ∀ a ∈ E, ∀ r, ((B a).filter fun i => r ∈ labels i).card ≤ L)
    {s q : ℕ} (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hq : 0 < q)
    (h : ∀ l : ℕ, 0 < l → l < q → ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (hsmall : ∀ a ∈ E, R + (↑(s + 1 : ℕ) : ℝ) * (1 + D * (L : ℝ)) +
        400 * (q : ℝ) ^ 2 * (∑ i ∈ C a, ‖z i - w a‖ ^ 2) ≤ (B a).card) :
    (∑ a ∈ E, bernoulliWeight M p a) * (q : ℝ) ^ s ≤ 8 * 32 ^ s := by
  let A (a : Finset β) := core (B a) z (w a) q
  have sub (a) : A a ⊆ B a := Finset.filter_subset _ _
  have pack : Packed M p labels E A (s + 1) ρ R := by
    refine ⟨hE, hp, fun a ha i hi => hind a ha i (sub a hi),
      fun a ha i hi => hmarg a ha i (sub a hi), ?_⟩
    intro a ha
    apply many (D := D) (L := L) _ _ (fun i hi => hD a ha i (sub a hi)) _ hR.le
    · exact le_of_add_le_add_right ((hsmall a ha).trans (loss (hBC a ha) z (w a) q))
    · intro r
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (sub a))).trans (hL a ha r)
  apply TestConcentration.rare pack hR hρ hrate z hz hq h
  exact fun a _ => ⟨w a, fun _ hi => (Finset.mem_filter.mp hi).2⟩

end BPSW.TestRms

#check @BPSW.TestRms.loss
#check @BPSW.TestRms.rare
#print axioms BPSW.TestRms.loss
#print axioms BPSW.TestRms.rare
