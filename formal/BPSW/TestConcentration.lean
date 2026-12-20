import BPSW.TestForcing

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking BPSW.TestForcing

namespace BPSW.TestConcentration

variable {ι β : Type*} [Fintype ι]

/-- Every outcome in E supplies a sufficiently large separated sample.
Only points occurring in such outcomes need the prescribed marginal. -/
structure Packed (M : Finset β) (p : β → ℝ) (labels : ι → Finset β)
    (E : Finset (Finset β)) (A : Finset β → Finset ι) (s : ℕ) (ρ R : ℝ) : Prop where
  subset : E ⊆ M.powerset
  prob : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1
  induced : ∀ a ∈ E, ∀ i ∈ A a, labels i ⊆ a
  marginal : ∀ a ∈ E, ∀ i ∈ A a, (∏ r ∈ labels i, p r) = ρ
  enough : ∀ a ∈ E, R ^ s ≤ ((tuples (A a) labels s).card : ℝ)

variable {M : Finset β} {p : β → ℝ} {labels : ι → Finset β}
    {E : Finset (Finset β)} {A : Finset β → Finset ι} {ρ R : ℝ}

/-- The original weight of E is controlled by how often a given tuple
can occur, with no union bound over the choices made after the draw. -/
theorem mass {s : ℕ} (H : Packed M p labels E A s ρ R) (hρ : 0 ≤ ρ) :
    (∑ a ∈ E, bernoulliWeight M p a) * R ^ s ≤
      ρ ^ s * ((E.biUnion (fun a => tuples (A a) labels s)).card : ℝ) := by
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
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ _)
      change _ ≤ (T.card : ℝ)
      rw [show (T.card : ℝ) = ∑ _u ∈ T, (1 : ℝ) by simp]
      apply Finset.sum_le_sum
      intro u _
      unfold expectation
      rw [← total M p]
      apply Finset.sum_le_sum
      intro a ha
      apply mul_le_of_le_one_right (positive H.prob a ha)
      simp only [total]
      split <;> simp

private theorem simplify {P N : ℝ} {q s : ℕ} (hR : 0 < R)
    (hsmall : ρ * N ≤ 8 * R) (hρ : 0 ≤ ρ) (hN : 0 ≤ N)
    (hm : P * R ^ (s + 1) * (q : ℝ) ^ s ≤ ρ ^ (s + 1) * (N * (4 * N) ^ s)) :
    P * (q : ℝ) ^ s ≤ 8 * 32 ^ s := by
  apply le_of_mul_le_mul_right _ (pow_pos hR (s + 1))
  calc
    _ = P * R ^ (s + 1) * (q : ℝ) ^ s := by ring
    _ ≤ _ := hm
    _ = (ρ * N) ^ (s + 1) * 4 ^ s := by rw [mul_pow, mul_pow, pow_succ N]; ring
    _ ≤ (8 * R) ^ (s + 1) * 4 ^ s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hρ hN) hsmall _) (by positivity)
    _ = _ := by
      rw [mul_pow, pow_succ (8 : ℝ), show (32 : ℝ) = 8 * 4 by norm_num, mul_pow]
      ring

/-- Simultaneous arc concentration on the actual successful draws.
The center and the retained points can depend on the draw. -/
theorem rare {s q : ℕ} (H : Packed M p labels E A (s + 1) ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hq : 0 < q)
    (h : ∀ l : ℕ, 0 < l → l < q → ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (hcenter : ∀ a ∈ E, ∃ w : ℂ, ∀ i ∈ A a, (q : ℝ) * ‖z i - w‖ ≤ 1 / 20) :
    (∑ a ∈ E, bernoulliWeight M p a) * (q : ℝ) ^ s ≤ 8 * 32 ^ s := by
  apply simplify hR hrate hρ (by positivity)
  refine (mul_le_mul_of_nonneg_right (mass H hρ) (by positivity : 0 ≤ (q : ℝ) ^ s)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ _)
  apply ArcTuple.count_le z hz hq h
  intro u hu
  obtain ⟨a,ha,hu'⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨w, hw⟩ := hcenter a ha
  exact ⟨w, fun j => hw _ ((Finset.mem_filter.mp hu').2.1 j)⟩

end BPSW.TestConcentration

#check @BPSW.TestConcentration.mass
#check @BPSW.TestConcentration.rare
#print axioms BPSW.TestConcentration.mass
#print axioms BPSW.TestConcentration.rare
