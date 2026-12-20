import BPSW.TestPacking
import BPSW.ForcedBernoulli

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking

namespace BPSW.TestForcing

variable {ι β : Type*}

noncomputable def required (labels : ι → Finset β) {s : ℕ} (u : Fin s → ι) :=
  Finset.univ.biUnion (fun j => labels (u j))

theorem force_tuple (M : Finset β) (p : β → ℝ)
    (labels : ι → Finset β) {s : ℕ} (u : Fin s → ι)
    (hsep : separated labels u) (hsub : ∀ j, labels (u j) ⊆ M)
    {ρ : ℝ} (hmarg : ∀ j, (∏ r ∈ labels (u j), p r) = ρ) (f : Finset β → ℝ) :
    (∑ A ∈ M.powerset.filter (fun A => required labels u ⊆ A), bernoulliWeight M p A * f A) =
      ρ ^ s * expectation M p (fun A => f (A ∪ required labels u)) := by
  have sub : required labels u ⊆ M := by
    intro r hr
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hr
    exact hsub j hj
  rw [ForcedBernoulli.sum_forced M _ sub]
  congr 1
  unfold required
  rw [Finset.prod_biUnion (fun i _ j _ h => (hsep i j h).2)]
  simp_rw [hmarg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable [Fintype ι]

/-- Joint admissibility can depend on the complete draw. The inclusion
probability of one separated tuple can still be factored out exactly. -/
theorem incidence (M : Finset β) (p : β → ℝ)
    (labels : ι → Finset β) {s : ℕ} (T : Finset (Fin s → ι))
    (E : Finset (Finset β)) (hE : E ⊆ M.powerset) (A : Finset β → Finset ι)
    (hT : ∀ a ∈ E, tuples (A a) labels s ⊆ T)
    (hind : ∀ a ∈ E, ∀ i ∈ A a, labels i ⊆ a)
    (hsep : ∀ u ∈ T, separated labels u) (hsub : ∀ u ∈ T, ∀ j, labels (u j) ⊆ M)
    {ρ : ℝ} (hmarg : ∀ u ∈ T, ∀ j, (∏ r ∈ labels (u j), p r) = ρ) :
    (∑ a ∈ E, bernoulliWeight M p a * ((tuples (A a) labels s).card : ℝ)) =
      ρ ^ s * ∑ u ∈ T, expectation M p (fun a =>
        if a ∪ required labels u ∈ E ∧ u ∈ tuples (A (a ∪ required labels u)) labels s
        then 1 else 0) := by
  let I (a : Finset β) (u : Fin s → ι) : ℝ :=
    if a ∈ E ∧ u ∈ tuples (A a) labels s then 1 else 0
  have row (a : Finset β) (ha : a ∈ E) :
      ((tuples (A a) labels s).card : ℝ) = ∑ u ∈ T, I a u := by
    simp only [I, ha, true_and, ← Finset.sum_filter]
    rw [show T.filter (fun u => u ∈ tuples (A a) labels s) = tuples (A a) labels s from
      by ext u; exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨hT a ha h,h⟩⟩]
    simp
  calc
    _ = ∑ a ∈ E, ∑ u ∈ T, bernoulliWeight M p a * I a u := by
      exact Finset.sum_congr rfl fun a ha => by rw [row a ha, Finset.mul_sum]
    _ = ∑ u ∈ T, ∑ a ∈ E, bernoulliWeight M p a * I a u := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      refine Eq.trans ?_ (force_tuple M p labels u (hsep u hu) (hsub u hu)
        (hmarg u hu) (fun a => I a u))
      have ext : E = M.powerset.filter (fun a => a ∈ E) := by
        ext a
        exact ⟨fun h => Finset.mem_filter.mpr ⟨hE h,h⟩, fun h => (Finset.mem_filter.mp h).2⟩
      conv_lhs => rw [ext, Finset.sum_filter]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a ∈ E ∧ u ∈ tuples (A a) labels s
      · have sub : required labels u ⊆ a := by
          intro r hr
          obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hr
          exact hind a h.1 (u j) ((Finset.mem_filter.mp h.2).2.1 j) hj
        rw [if_pos h.1, if_pos sub]
      · simp [I,h]

end BPSW.TestForcing

#check @BPSW.TestForcing.force_tuple
#check @BPSW.TestForcing.incidence
#print axioms BPSW.TestForcing.force_tuple
#print axioms BPSW.TestForcing.incidence
