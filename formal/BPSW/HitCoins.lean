import BPSW.WordRange

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordLabels

namespace BPSW.HitCoins

variable {ι : Type*}

/-- The finite experiment contains one bit per prime and one private
bit per candidate point. -/
noncomputable def bits (S : Finset ℕ) (I : Finset ι) : Finset (ℕ ⊕ ι) :=
  S.image Sum.inl ∪ I.image Sum.inr

noncomputable def setup {S : Finset ℕ} (hS : Primes S) (I : Finset ι) : Labels (bits S I) where
  S := S
  prime := hS
  tag := Sum.inl
  r := Sum.elim id (fun _ => 1)
  left := fun _ => rfl
  mem := fun _ hr => Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hr)

/-- Formal labels are defined for all points, even when only the coins
of members of I occur in the experiment. -/
noncomputable def labels (w : ι → Finset ℕ) (i : ι) : Finset (ℕ ⊕ ι) :=
  insert (Sum.inr i) ((w i).image Sum.inl)

noncomputable def prob (w : ι → Finset ℕ) (p : ℕ → ℝ) (ρ : ℝ) : ℕ ⊕ ι → ℝ :=
  Sum.elim p (fun i => ρ / ∏ r ∈ w i, p r)

private theorem coin_notMem_prime_image (w : ι → Finset ℕ) (i : ι) :
    (Sum.inr i : ℕ ⊕ ι) ∉ (w i).image Sum.inl := by
  simp [Finset.mem_image]

theorem subset (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (i : ι)
    (hi : i ∈ I) (hw : w i ⊆ S) : labels w i ⊆ bits S I := by
  intro b hb
  rcases Finset.mem_insert.mp hb with he | hb
  · subst b
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr hi)
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl (hw hr))

theorem high_eq {S : Finset ℕ} (hS : Primes S) (I : Finset ι)
    (w : ι → Finset ℕ) (i : ι) (hw : w i ⊆ S) :
    high (setup hS I) (labels w i) = w i := by
  ext r
  rw [mem_high]
  change r ∈ S ∧ (Sum.inl r : ℕ ⊕ ι) ∈ labels w i ↔ r ∈ w i
  have he : (Sum.inl r : ℕ ⊕ ι) ∈ labels w i ↔ r ∈ w i := by
    simp [labels, Finset.mem_image]
  rw [he]
  exact ⟨And.right, fun hr => ⟨hw hr, hr⟩⟩

theorem width (w : ι → Finset ℕ) (i : ι) {D : ℕ} (h : (w i).card ≤ D) :
    (labels w i).card ≤ D + 1 := by
  rw [labels, Finset.card_insert_of_notMem (coin_notMem_prime_image w i),
    Finset.card_image_of_injective _ Sum.inl_injective]
  exact Nat.add_le_add_right h 1

/-- The probability of the private coin cancels the product over this
point's prime labels. -/
theorem marginal (w : ι → Finset ℕ) (p : ℕ → ℝ) {ρ : ℝ} (i : ι)
    (hρ : 0 < ρ) (h : 2 * ρ ≤ ∏ r ∈ w i, p r) :
    (∏ b ∈ labels w i, prob w p ρ b) = ρ := by
  rw [labels, Finset.prod_insert (coin_notMem_prime_image w i),
    Finset.prod_image Sum.inl_injective.injOn]
  change (ρ / (∏ r ∈ w i, p r)) * (∏ r ∈ w i, p r) = ρ
  exact div_mul_cancel₀ _ (by linarith only [hρ, h])

private theorem coin_bounds (w : ι → Finset ℕ) (p : ℕ → ℝ) {ρ : ℝ} (i : ι)
    (hρ : 0 < ρ) (h : 2 * ρ ≤ ∏ r ∈ w i, p r) :
    0 ≤ prob w p ρ (Sum.inr i) ∧ 2 * prob w p ρ (Sum.inr i) ≤ 1 := by
  have hd : 0 < ∏ r ∈ w i, p r := by linarith only [hρ, h]
  change 0 ≤ ρ / (∏ r ∈ w i, p r) ∧ 2 * (ρ / (∏ r ∈ w i, p r)) ≤ 1
  refine ⟨div_nonneg hρ.le hd.le, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hd, one_mul]
  exact h

theorem prob_bounds (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hp : ∀ r ∈ S, 0 ≤ p r ∧ p r ≤ 1)
    (hcoin : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r) :
    ∀ b ∈ bits S I, 0 ≤ prob w p ρ b ∧ prob w p ρ b ≤ 1 := by
  intro b hb
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    exact hp r hr
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hlo, hug⟩ := coin_bounds w p i hρ (hcoin i hi)
    exact ⟨hlo, by linarith only [hug]⟩

theorem small {S : Finset ℕ} (hS : Primes S) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hp : ∀ r ∈ S, 2 * p r ≤ (r : ℝ) ^ (-89 / 100 : ℝ))
    (hcoin : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r) :
    ∀ b ∈ bits S I, 2 * prob w p ρ b ≤ ((setup hS I).r b : ℝ) ^ (-89 / 100 : ℝ) := by
  intro b hb
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    exact hp r hr
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    change 2 * prob w p ρ (Sum.inr i) ≤ ((1 : ℕ) : ℝ) ^ (-89 / 100 : ℝ)
    simpa only [Nat.cast_one, Real.one_rpow] using (coin_bounds w p i hρ (hcoin i hi)).2

/-- Distinct points share exactly their common prime labels. -/
theorem inter (w : ι → Finset ℕ) {i j : ι} (h : i ≠ j) :
    labels w i ∩ labels w j = ((w i ∩ w j).image Sum.inl : Finset (ℕ ⊕ ι)) := by
  ext b
  cases b with
  | inl r => simp [labels, Finset.mem_image]
  | inr k =>
    by_cases hk : i = k
    · subst k
      simp [labels, Finset.mem_image, h.symm]
    · have hk' : k ≠ i := fun he => hk he.symm
      simp [labels, Finset.mem_image, hk']

end BPSW.HitCoins

#check @BPSW.HitCoins.subset
#check @BPSW.HitCoins.high_eq
#check @BPSW.HitCoins.width
#check @BPSW.HitCoins.marginal
#check @BPSW.HitCoins.prob_bounds
#check @BPSW.HitCoins.small
#check @BPSW.HitCoins.inter
#print axioms BPSW.HitCoins.subset
#print axioms BPSW.HitCoins.high_eq
#print axioms BPSW.HitCoins.width
#print axioms BPSW.HitCoins.marginal
#print axioms BPSW.HitCoins.prob_bounds
#print axioms BPSW.HitCoins.small
#print axioms BPSW.HitCoins.inter
