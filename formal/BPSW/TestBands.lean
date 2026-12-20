import BPSW.TestBand

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.JointBernoulli Real

namespace BPSW.TestBands

variable {ι β δ : Type*} [Fintype ι]

/-- One conductor interval with its fixed twist and moment parameter. -/
structure Band (M : Finset β) (U : ℕ → Finset β) (r : β → ℕ)
    (b : ι → ℕ) (x : ℕ) (J : ℝ) where
  F : ℝ
  S : Finset ℕ
  j : ℕ
  t : ι → ℂ
  mem_interval : ∀ m ∈ S, F ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * F
  support_subset : ∀ m ∈ S, U m ⊆ M
  support_product : ∀ m ∈ S, (∏ i ∈ U m, r i) = m
  twist_norm : ∀ i, ‖t i‖ = 1
  moment_pos : 0 < j
  scale_one_le : 1 ≤ F
  scale_log_lower : 100 * log 2 ≤ log F / 3
  moment_log_upper : 200 * log j ≤ log x
  scale_comparison_lower : 23 * log F ≤ 10 * j * log x
  scale_comparison_upper : 100 * j * log x ≤ 231 * log F
  large_mean : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
    (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖

variable [Nonempty ι]

/-- The probability of a covered bad event is at most the sum of the
individual conductor-band bounds. -/
theorem rare_sum (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (r : β → ℕ)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (U : ℕ → Finset β) {J : ℝ}
    (hJ : 0 < J) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hJmax : 1000 * log J ≤ log x) (D : Finset δ)
    (bands : δ → Band M U r b x J) (bad : Finset β → Finset β → Prop)
    (hcover : ∀ a ∈ M.powerset, ∀ c ∈ M.powerset, bad a c →
      ∃ d ∈ D, ∃ m ∈ (bands d).S, U m ⊆ a ∪ c) :
    (∑ a ∈ M.powerset, ∑ c ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p c * (if bad a c then (1 : ℝ) else 0)) ≤
      ∑ d ∈ D, (bands d).F ^ (-68 / 100 : ℝ) := by
  let w := bernoulliWeight M p
  let I (a c : Finset β) (d : δ) : ℝ :=
    if ∃ m ∈ (bands d).S, U m ⊆ a ∪ c then 1 else 0
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ c ∈ M.powerset, ∑ d ∈ D, w a * w c * I a c d := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro c hc
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (MasterBernoulli.positive hp a ha) (MasterBernoulli.positive hp c hc))
      have hn (d : δ) (_ : d ∈ D) : 0 ≤ I a c d := by
        unfold I
        split <;> simp
      split
      · next h =>
          obtain ⟨d, hd, hm⟩ := hcover a ha c hc h
          simpa only [I, if_pos hm] using Finset.single_le_sum hn hd
      · exact Finset.sum_nonneg hn
    _ = ∑ d ∈ D, ∑ a ∈ M.powerset, ∑ c ∈ M.powerset, w a * w c * I a c d := by
      rw [Finset.sum_comm (s := D)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d _
      let band := bands d
      exact TestBand.rare M p hp r hsmall b hinj hprime hx band.S band.mem_interval U
        band.support_subset band.support_product band.t band.twist_norm band.moment_pos hJ
        band.scale_one_le band.scale_log_lower hpop band.moment_log_upper hJmax
        band.scale_comparison_lower band.scale_comparison_upper band.large_mean

/-- If every band has scale at least F₀, the union costs at most the
number of bands times the bound at F₀. -/
theorem rare (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (r : β → ℕ)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (U : ℕ → Finset β) {J : ℝ}
    (hJ : 0 < J) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hJmax : 1000 * log J ≤ log x) (D : Finset δ)
    (bands : δ → Band M U r b x J) {F₀ : ℝ}
    (hF₀ : 0 < F₀) (hscale : ∀ d ∈ D, F₀ ≤ (bands d).F)
    (bad : Finset β → Finset β → Prop)
    (hcover : ∀ a ∈ M.powerset, ∀ c ∈ M.powerset, bad a c →
      ∃ d ∈ D, ∃ m ∈ (bands d).S, U m ⊆ a ∪ c) :
    (∑ a ∈ M.powerset, ∑ c ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p c * (if bad a c then (1 : ℝ) else 0)) ≤
      D.card * F₀ ^ (-68 / 100 : ℝ) := by
  refine (rare_sum M p hp r hsmall b hinj hprime hx U hJ hpop hJmax D bands bad hcover).trans ?_
  calc
    _ ≤ ∑ _d ∈ D, F₀ ^ (-68 / 100 : ℝ) :=
      Finset.sum_le_sum fun d hd =>
        Real.rpow_le_rpow_of_nonpos hF₀ (hscale d hd) (by norm_num)
    _ = _ := by simp

end BPSW.TestBands

#check @BPSW.TestBands.rare_sum
#check @BPSW.TestBands.rare
#print axioms BPSW.TestBands.rare_sum
#print axioms BPSW.TestBands.rare
