import BPSW.HitSpread

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.HitMoment BPSW.HitSpread BPSW.MasterBernoulli
open BPSW.MasterAverage BPSW.JointBernoulli

namespace BPSW.HitRisk

variable {ι β : Type*} {M : Finset β} {p : β → ℝ}

/-- Losing a nonnegative amount on a base event only costs its
unconditional expectation. No independence with the event is needed. -/
theorem restrict (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (base keep : Finset β → Prop)
    (f : Finset β → ℝ) (hf : ∀ a ∈ M.powerset, 0 ≤ f a)
    {t : ℝ} (ht : 0 < t) (h : ∀ a ∈ M.powerset, t > f a → keep a) :
    chance M p base - expectation M p f / t ≤
      chance M p (fun a => base a ∧ keep a) := by
  rw [sub_le_comm, le_div_iff₀ ht]
  unfold chance expectation
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have hw := positive hp a ha
  by_cases hb : base a
  · rw [if_pos hb]
    by_cases hk : keep a
    · rw [if_pos ⟨hb,hk⟩,sub_self,zero_mul]
      exact mul_nonneg hw (hf a ha)
    · rw [if_neg (fun h => hk h.2),sub_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt fun hh => hk (h a ha hh)) hw
  · rw [if_neg hb, if_neg (fun h => hb h.1), sub_zero,zero_mul]
    exact mul_nonneg hw (hf a ha)

noncomputable def risk (M : Finset β) (labels : ι → Finset β) (I : Finset ι)
    (μ : ℝ) (a : Finset β) :=
  (((points I labels a).card : ℝ) - μ)^2 + energy M labels (points I labels a)

theorem expected (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (I : Finset ι) (labels : ι → Finset β)
    (h : ∀ i ∈ I, labels i ⊆ M) {μ : ℝ} (hm : (∑ i ∈ I, ∏ r ∈ labels i, p r) = μ) :
    expectation M p (risk M labels I μ) ≤ 2 * spread M labels I p := by
  subst μ
  have he := mean_energy M I labels p h
  have hv := variance M I labels p h
  have hs := second_le M I labels p h (fun i hi => (hp i hi).1)
  unfold expectation at he hv
  unfold expectation risk
  simp_rw [mul_add,Finset.sum_add_distrib]
  linarith only [he,hv,hs]

def good (I : Finset ι) (labels : ι → Finset β) (D : ℕ) (μ e : ℝ) (a : Finset β) : Prop :=
  μ - 2*e ≤ (trim labels (points I labels a) D).card ∧
    ((points I labels a).card : ℝ) ≤ μ + e

theorem sufficient (I : Finset ι) (labels : ι → Finset β)
    (h : ∀ i ∈ I, labels i ⊆ M) (D : ℕ) {μ e t : ℝ} (he : 0 ≤ e)
    (ht : t ≤ e^2) (hd : t ≤ e * (D + 1 : ℝ)) (a : Finset β)
    (hr : risk M labels I μ a < t) : good I labels D μ e a := by
  let B := points I labels a
  let V := trim labels B D
  have hn : 0 ≤ energy M labels B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : ((B.card : ℝ) - μ)^2 + energy M labels B < t := hr
  have hh : |(B.card : ℝ) - μ| ≤ e := by
    exact (sq_le_sq₀ (abs_nonneg _) he).mp (by rw [sq_abs]; linarith only [hu,ht,hn])
  obtain ⟨hl,hh'⟩ := abs_le.mp hh
  have hu' := removed M labels B D (fun i hi => h i (Finset.mem_filter.mp hi).1)
  have hc : ((B \ V).card : ℝ) ≤ e := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (D:ℝ) + 1)
    exact hu'.trans (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hu.le.trans hd))
  have hs : V ⊆ B := Finset.filter_subset _ _
  have hv : ((B \ V).card : ℝ) + V.card = B.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hs
  change μ - 2*e ≤ V.card ∧ (B.card : ℝ) ≤ μ + e
  constructor <;> linarith only [hl,hh',hv,hc]

/-- The expected sum of squared degrees already controls the
variance. One threshold therefore suffices for both errors. -/
theorem mass (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (I : Finset ι) (labels : ι → Finset β)
    (h : ∀ i ∈ I, labels i ⊆ M) {μ : ℝ} (hm : (∑ i ∈ I, ∏ r ∈ labels i, p r) = μ)
    (D : ℕ) {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t)
    (hs : t ≤ e^2) (hd : t ≤ e * (D + 1 : ℝ)) (base : Finset β → Prop) :
    chance M p base - 2 * spread M labels I p / t ≤
      chance M p (fun a => base a ∧ good I labels D μ e a) := by
  refine le_trans (sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (expected hp I labels h hm) ht.le)) ?_
  refine restrict hp base _ _ ?_ ht (fun a _ => sufficient I labels h D he hs hd a)
  exact fun _ _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end BPSW.HitRisk

#check @BPSW.HitRisk.restrict
#check @BPSW.HitRisk.expected
#check @BPSW.HitRisk.sufficient
#check @BPSW.HitRisk.mass
#print axioms BPSW.HitRisk.restrict
#print axioms BPSW.HitRisk.expected
#print axioms BPSW.HitRisk.sufficient
#print axioms BPSW.HitRisk.mass
