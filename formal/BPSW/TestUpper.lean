import BPSW.TestCoupling

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking
open BPSW.TestConcentration BPSW.TestForcing BPSW.TestCoupling

namespace BPSW.TestUpper

variable {ι β γ δ : Type*} [Fintype ι]

/-- Every matched tuple has a word from a fixed family for this pair
of unforced draws. The choice of word can depend on the tuple. -/
theorem cover {s q : ℕ} (T : Finset (Fin (s + 1) → ι))
    (W : Finset δ) (z : δ → ι → ℂ) (hq : 0 < q)
    (hz : ∀ d ∈ W, ∀ i, ‖z d i‖ = 1)
    (hs : ∀ d ∈ W, ∀ l : ℕ, 0 < l → l < q →
      ‖∑ i, z d i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (hc : ∀ u ∈ T, ∃ d ∈ W, ∃ w : ℂ, ∀ j, (q : ℝ) * ‖z d (u j) - w‖ ≤ 1 / 20) :
    (T.card : ℝ) * (q : ℝ) ^ s ≤
      W.card * (4 : ℝ) ^ s * (Fintype.card ι : ℝ) ^ (s + 1) := by
  let V (d : δ) := T.filter fun u => ∃ w : ℂ, ∀ j, (q : ℝ) * ‖z d (u j) - w‖ ≤ 1 / 20
  have hn : (T.card : ℝ) ≤ ∑ d ∈ W, ((V d).card : ℝ) := by
    have sub : T ⊆ W.biUnion V := by
      intro u hu
      obtain ⟨d,hd,h⟩ := hc u hu
      exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨hu,h⟩⟩
    exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (q : ℝ) ^ s)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _d ∈ W, (Fintype.card ι : ℝ) * (4 * (Fintype.card ι : ℝ)) ^ s :=
      Finset.sum_le_sum fun d hd => ArcTuple.count_le (z d) (hz d hd) hq (hs d hd) (V d)
        (fun _ hu => (Finset.mem_filter.mp hu).2)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow, pow_succ]
      ring

/-- Average a uniform good-pair bound against the two independent
unforced draws, allowing any exceptional set of pairs. -/
theorem average {M : Finset β} {p : β → ℝ} (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (bad : Finset β → Finset β → Prop) (Z : Finset β → Finset β → ℝ)
    {G U : ℝ} (hG : 0 ≤ G)
    (hbad : ∀ a ∈ M.powerset, ∀ b ∈ M.powerset, Z a b ≤ U)
    (hgood : ∀ a ∈ M.powerset, ∀ b ∈ M.powerset, ¬ bad a b → Z a b ≤ G) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * Z a b) ≤ G +
      U * ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
        bernoulliWeight M p b * (if bad a b then 1 else 0) := by
  let w := bernoulliWeight M p
  have he : G = ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, w a * w b * G := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp [w,total]
  conv_rhs => lhs; rw [he]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  have hh : Z a b ≤ G + U * (if bad a b then 1 else 0) := by
    by_cases h : bad a b
    · rw [if_pos h, mul_one]
      exact (hbad a ha b hb).trans (le_add_of_nonneg_left hG)
    · rw [if_neg h, mul_zero, add_zero]
      exact hgood a ha b hb h
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (positive hp a ha)
    (positive hp b hb))).trans ?_
  unfold w
  exact le_of_eq (by ring)

end BPSW.TestUpper

#check @BPSW.TestUpper.cover
#check @BPSW.TestUpper.average
#print axioms BPSW.TestUpper.cover
#print axioms BPSW.TestUpper.average
