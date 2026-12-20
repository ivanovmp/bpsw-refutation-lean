import BPSW.TestCollision
import BPSW.TestConcentration

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking
open BPSW.TestConcentration BPSW.TestForcing

namespace BPSW.TestCoupling

variable {ι β γ : Type*} [Fintype ι]

/-- Unforced draws whose completion at u realizes an admissible tuple. -/
noncomputable def completions (M : Finset β) (labels : ι → Finset β)
    (E : Finset (Finset β)) (A : Finset β → Finset ι) {s : ℕ} (u : Fin s → ι) :=
  M.powerset.filter fun a =>
    a ∪ required labels u ∈ E ∧ u ∈ tuples (A (a ∪ required labels u)) labels s

noncomputable def agree {τ α : Type*} [Fintype τ] (C : τ → Finset α)
    (r : τ → α → γ) (a b : α) : Finset τ :=
  Finset.univ.filter fun u => a ∈ C u ∧ b ∈ C u ∧ r u a = r u b

/-- Raw count of tuple witnesses for a fixed pair of unforced draws. -/
noncomputable def matched (M : Finset β) (labels : ι → Finset β)
    (E : Finset (Finset β)) (A : Finset β → Finset ι)
    {s : ℕ} (r : (Fin s → ι) → Finset β → γ) (a b : Finset β) :=
  agree (fun u => completions M labels E A u) r a b

variable {M : Finset β} {p : β → ℝ} {labels : ι → Finset β}
    {E : Finset (Finset β)} {A : Finset β → Finset ι} {ρ R : ℝ} {s : ℕ}

/-- The sum over all forced tuples has a lower bound before any
conditioning on records. Unused tuples have zero weight. -/
theorem one (H : Packed M p labels E A s ρ R) :
    (∑ a ∈ E, bernoulliWeight M p a) * R ^ s ≤
      ρ ^ s * ∑ u : Fin s → ι, ∑ a ∈ completions M labels E A u,
        bernoulliWeight M p a := by
  let T := E.biUnion (fun a => tuples (A a) labels s)
  have hT (a) (ha : a ∈ E) : tuples (A a) labels s ⊆ T := fun _ h =>
    Finset.mem_biUnion.mpr ⟨a, ha, h⟩
  have typ (u) (hu : u ∈ T) :
      separated labels u ∧ (∀ j, labels (u j) ⊆ M) ∧
        ∀ j, (∏ r ∈ labels (u j), p r) = ρ := by
    obtain ⟨a,ha,hu'⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hm,hs⟩ := (Finset.mem_filter.mp hu').2
    exact ⟨hs, fun j => (H.induced a ha _ (hm j)).trans (Finset.mem_powerset.mp (H.subset ha)),
      fun j => H.marginal a ha _ (hm j)⟩
  calc
    _ ≤ ∑ a ∈ E, bernoulliWeight M p a * ((tuples (A a) labels s).card : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (H.enough a ha) (positive H.prob a (H.subset ha))
    _ = _ := incidence M p labels T E H.subset A hT H.induced (fun u h => (typ u h).1)
        (fun u h => (typ u h).2.1) (fun u h => (typ u h).2.2)
    _ = ρ ^ s * ∑ u ∈ T, ∑ a ∈ completions M labels E A u, bernoulliWeight M p a := by
      simp only [completions, expectation, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    _ = _ := by
      congr 1
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro u _ hu
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp ha
      exact (hu (hT _ h1 h2)).elim

private theorem comparison {P W N K Z : ℝ} (hN : 0 < N) (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hρ : 0 ≤ ρ) (hR : 0 < R) (hrate : ρ * N ≤ 8 * R)
    (h1 : P * R ^ s ≤ ρ ^ s * W) (h2 : W ^ 2 ≤ N ^ s * K * Z) :
    P ^ 2 * N ^ s ≤ 8 ^ (2 * s) * K * Z := by
  have hw : P * N ^ s ≤ 8 ^ s * W := by
    apply le_of_mul_le_mul_right _ (pow_pos hR s)
    calc
      _ = (P * R ^ s) * N ^ s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (pow_nonneg hN.le s)
      _ = (ρ * N) ^ s * W := by rw [mul_pow]; ring
      _ ≤ (8 * R) ^ s * W :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hρ hN.le) hrate _) hW
      _ = _ := by rw [mul_pow]; ring
  apply le_of_mul_le_mul_right _ (pow_pos hN s)
  calc
    _ = (P * N ^ s) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hw 2
    _ = (8 ^ s) ^ 2 * W ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [Nat.mul_comm 2 s, pow_mul]; ring

/-- Two independent completions sharing a record. The population tuple
is outside the unforced sampling law and remains uniform in the count. -/
theorem two [Nonempty ι] (H : Packed M p labels E A s ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (r : (Fin s → ι) → Finset β → γ) (V : (Fin s → ι) → Finset γ)
    (hv : ∀ u, ∀ a ∈ completions M labels E A u, r u a ∈ V u)
    {K : ℝ} (hK : ∀ u, ((V u).card : ℝ) ≤ K) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 * (Fintype.card ι : ℝ) ^ s ≤
      8 ^ (2 * s) * K * ∑ a ∈ M.powerset, ∑ b ∈ M.powerset,
        bernoulliWeight M p a * bernoulliWeight M p b *
          ((matched M labels E A r a b).card : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hP := Finset.sum_nonneg (s := E) fun a ha => positive H.prob a (H.subset ha)
  have hW : 0 ≤ ∑ u : Fin s → ι, ∑ a ∈ completions M labels E A u, bernoulliWeight M p a :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a ha =>
      positive H.prob a (Finset.mem_filter.mp ha).1
  have hh := TestCollision.cauchy_records Finset.univ M.powerset (bernoulliWeight M p)
    (fun u : Fin s → ι => completions M labels E A u) (fun _ _ => Finset.filter_subset _ _)
    r V (fun u _ => hv u) K (fun u _ => hK u)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hh
  exact comparison hN hP hW hρ hR hrate (one H) hh

end BPSW.TestCoupling

#check @BPSW.TestCoupling.one
#check @BPSW.TestCoupling.two
#print axioms BPSW.TestCoupling.one
#print axioms BPSW.TestCoupling.two
