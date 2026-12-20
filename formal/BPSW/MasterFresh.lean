import BPSW.MasterThinning

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterFresh

open MasterThinning MasterStages MasterSupport
variable {α β γ Ω : Type*}

/-- Success is fixed before X. A fresh outcome can be used for each X.
Pure witnesses can carry any of the tags with trivial extra character. -/
theorem availability_for_all (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (M : Finset β) (E : Finset Ω) (T : Finset γ)
    (selected : Ω → Finset β) (p : β → ℝ) (w : Ω → ℝ)
    {B D m r s l N k : ℕ} {ρ q : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (h : DominatedThinning M E selected p w)
    (hSupply : ∀ ω ∈ E, ∀ X : Finset β, X.card < r * s → (X ∩ selected ω).card ≤ k →
      ∃ U : Finset γ, U ⊆ T ∧ q ≤ (U.card : ℝ) ∧ ∀ t ∈ U, ∃ a : α,
        Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ E, w ω) - ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q)
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N) :
    ∀ X : Finset β, X.card < r * s → Available high full tag valid B D m r X := by
  intro X hX
  let bad (ω : Ω) := k < (X ∩ selected ω).card
  let tags (ω : Ω) := T.filter fun t => ∃ a : α,
    Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω
  have hcount (ω : Ω) (hω : ω ∈ E) (hgood : ¬bad ω) : q ≤ ((tags ω).card : ℝ) := by
    obtain ⟨U, hU, hqU, hrec⟩ := hSupply ω hω X hX (le_of_not_gt hgood)
    have hsub : U ⊆ tags ω := fun t ht => Finset.mem_filter.mpr ⟨hU ht, hrec t ht⟩
    exact hqU.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hloss : (∑ ω ∈ E.filter bad, w ω) ≤
      ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ) := by
    refine le_trans (sum_success_card_inter_gt_le h X k hρ hρ1 hp) ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hX.le) hρ) (Nat.cast_nonneg _)
  have hgood : (∑ ω ∈ E, w ω) - ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ) ≤
      ∑ ω ∈ E.filter (fun ω => ¬ bad ω), w ω := by
    apply sub_le_iff_le_add.mpr
    rw [add_comm, ← Finset.sum_filter_add_sum_filter_not E bad w]
    exact add_le_add_left hloss _
  refine available_of_thinning high full tag valid X M E T tags selected p w
    hρ hρ1 hp h (fun _ _ => Finset.filter_subset _ _)
    (fun _ _ _ ht => (Finset.mem_filter.mp ht).2) (hLower.trans_le ?_) hNeed
  calc
    _ ≤ (∑ ω ∈ E.filter (fun ω => ¬bad ω), w ω) * q :=
      mul_le_mul_of_nonneg_right hgood hq
    _ ≤ ∑ ω ∈ E.filter (fun ω => ¬bad ω), w ω * ((tags ω).card : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he, hn⟩ := Finset.mem_filter.mp hω
      exact mul_le_mul_of_nonneg_left (hcount ω he hn) (h.nonnegative ω he)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ω hω _ => mul_nonneg (h.nonnegative ω hω) (Nat.cast_nonneg _)

end BPSW.MasterFresh

#check @BPSW.MasterFresh.availability_for_all
#print axioms BPSW.MasterFresh.availability_for_all
