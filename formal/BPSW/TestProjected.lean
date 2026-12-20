import BPSW.TestOverlap

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.TestProjected

open JointBernoulli

variable {β : Type*}

/-- For a fixed first draw a, an intersection of size at least l
includes an l-element subset of a. Each such event costs at most δ^l. -/
private theorem fixed (M a : Finset β) (ha : a ⊆ M) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) {δ : ℝ}
    (hpδ : ∀ i ∈ a, p i ≤ δ) (l : ℕ) :
    (∑ b ∈ M.powerset, bernoulliWeight M p b * (if l ≤ (a ∩ b).card then 1 else 0)) ≤
      (a.card.choose l : ℝ) * δ ^ l := by
  let S := a.powersetCard l
  let I (b U : Finset β) : ℝ := if U ⊆ b then bernoulliWeight M p b else 0
  have hI (b : Finset β) (hb : b ∈ M.powerset) (U : Finset β) : 0 ≤ I b U :=
    ite_nonneg (MasterBernoulli.positive hp b hb) le_rfl
  have hCover (b : Finset β) (hb : b ∈ M.powerset) :
      bernoulliWeight M p b * (if l ≤ (a ∩ b).card then 1 else 0) ≤ ∑ U ∈ S, I b U := by
    by_cases h : l ≤ (a ∩ b).card
    · obtain ⟨U, hU, hSize⟩ := Finset.exists_subset_card_eq h
      have hUA : U ⊆ a := hU.trans Finset.inter_subset_left
      have hUB : U ⊆ b := hU.trans Finset.inter_subset_right
      have hUS : U ∈ S := Finset.mem_powersetCard.mpr ⟨hUA, hSize⟩
      calc
        _ = I b U := by simp [I, h, hUB]
        _ ≤ _ := Finset.single_le_sum (fun V _ => hI b hb V) hUS
    · rw [if_neg h, mul_zero]
      exact Finset.sum_nonneg fun U _ => hI b hb U
  have hOne (U : Finset β) (hU : U ∈ S) : (∑ b ∈ M.powerset, I b U) ≤ δ ^ l := by
    obtain ⟨hUA, hCard⟩ := Finset.mem_powersetCard.mp hU
    have hUM : U ⊆ M := hUA.trans ha
    unfold I
    rw [← Finset.sum_filter, MasterThinning.sum_containing_eq_prod M U p hUM, ← hCard,
      ← Finset.prod_const]
    exact Finset.prod_le_prod (fun i hi => (hp i (hUM hi)).1) (fun i hi => hpδ i (hUA hi))
  calc
    _ ≤ ∑ b ∈ M.powerset, ∑ U ∈ S, I b U := Finset.sum_le_sum hCover
    _ = ∑ U ∈ S, ∑ b ∈ M.powerset, I b U := Finset.sum_comm
    _ ≤ ∑ _U ∈ S, δ ^ l := Finset.sum_le_sum hOne
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]

/-- Only the selected high labels need small inclusion probabilities.
The full experiment can contain arbitrarily many additional point coins. -/
theorem projected (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (H : Finset β) (hs : H ⊆ M) (hpδ : ∀ i ∈ H, p i ≤ δ) (k l : ℕ) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a * bernoulliWeight M p b *
      (if (a ∩ H).card ≤ k ∧ l ≤ ((a ∩ H) ∩ b).card then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ k * δ ^ l := by
  have hFirst (a : Finset β) (_ha : a ∈ M.powerset) :
      (∑ b ∈ M.powerset, bernoulliWeight M p b *
        (if (a ∩ H).card ≤ k ∧ l ≤ ((a ∩ H) ∩ b).card then (1 : ℝ) else 0)) ≤
        (2 : ℝ) ^ k * δ ^ l := by
    by_cases hCard : (a ∩ H).card ≤ k
    · have hChoose : (a ∩ H).card.choose l ≤ 2 ^ (a ∩ H).card := by
        rw [← Finset.card_powersetCard l (a ∩ H), ← Finset.card_powerset (a ∩ H)]
        exact Finset.card_le_card fun U hU =>
          Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
      have hCount : ((a ∩ H).card.choose l : ℝ) ≤ (2 : ℝ) ^ (a ∩ H).card := by exact_mod_cast hChoose
      simp only [hCard, true_and]
      exact (fixed M (a ∩ H) (Finset.inter_subset_right.trans hs) p hp
        (fun i hi => hpδ i (Finset.mem_inter.mp hi).2) l).trans
        (mul_le_mul_of_nonneg_right
          (hCount.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hCard)) (pow_nonneg hδ _))
    · simp [hCard, mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k) (pow_nonneg hδ l)]
  calc
    _ = ∑ a ∈ M.powerset, bernoulliWeight M p a * ∑ b ∈ M.powerset,
        bernoulliWeight M p b * (if (a ∩ H).card ≤ k ∧ l ≤ ((a ∩ H) ∩ b).card then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ a ∈ M.powerset, bernoulliWeight M p a * ((2 : ℝ) ^ k * δ ^ l) :=
      Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (hFirst a ha) (MasterBernoulli.positive hp a ha)
    _ = _ := by rw [← Finset.sum_mul, MasterBernoulli.total, one_mul]

end BPSW.TestProjected

#check @BPSW.TestProjected.projected
#print axioms BPSW.TestProjected.projected
