import BPSW.NeutralSubsetFourierStarter
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.NeutralSubsetEnergy

variable {ι G : Type*} [CommGroup G] [Fintype G]

/-- The sum of the real character deficits on the selected indices. -/
noncomputable def characterEnergy (S : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) : ℝ :=
  ∑ i ∈ S, (1 - (χ (Additive.ofMul (g i))).re)

private theorem norm_one_add_le_energy (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 + z‖ ≤ 2 * Real.exp (-(1 - z.re) / 4) := by
  have hzSq : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  have hSq : ‖1 + z‖ ^ 2 = 4 - 2 * (1 - z.re) := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, hzSq,
      one_mul, Complex.conj_re]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖1 + z‖ ^ 2 = 4 - 2 * (1 - z.re) := hSq
    _ ≤ 4 * Real.exp (-(1 - z.re) / 2) := by
      linarith only [Real.add_one_le_exp (-(1 - z.re) / 2)]
    _ = (2 * Real.exp (-(1 - z.re) / 4)) ^ 2 := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
        show -(1 - z.re) / 4 + -(1 - z.re) / 4 = -(1 - z.re) / 2 by ring]
      norm_num

/-- A character's contribution is bounded by the exponential of its
negative energy, times the contribution of the trivial character. -/
theorem character_product_norm_le_energy (S : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) :
    ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖ ≤
      (2 : ℝ) ^ S.card * Real.exp (-characterEnergy S g χ / 4) := by
  rw [norm_prod]
  calc
    (∏ i ∈ S, ‖1 + χ (Additive.ofMul (g i))‖) ≤
        ∏ i ∈ S, (2 * Real.exp (-(1 - (χ (Additive.ofMul (g i))).re) / 4)) := by
      apply Finset.prod_le_prod (fun p _ => norm_nonneg _)
      intro i _
      exact norm_one_add_le_energy _ (χ.norm_apply _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
      rw [characterEnergy, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- The logarithmic energy threshold gives the strict finite Fourier bound
used by the neutral-subset theorem. -/
theorem fourier_bound_of_character_energy (S : Finset ι) (g : ι → G)
    (hEnergy : ∀ χ : AddChar (Additive G) ℂ, χ ≠ 1 →
      4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy S g χ)
    (hSize : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ S.card) :
    (∑ χ ∈ Finset.univ.erase (1 : AddChar (Additive G) ℂ),
        ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) + (Fintype.card G : ℝ) <
      (2 : ℝ) ^ S.card := by
  let m : ℝ := Fintype.card G
  have hm : 0 < m := by
    change (0 : ℝ) < (Fintype.card G : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have h2m : 0 < 2 * m := by positivity
  let T := Finset.univ.erase (1 : AddChar (Additive G) ℂ)
  have hCount : (T.card : ℝ) ≤ m := by
    have hh := Finset.card_le_card (Finset.erase_subset
      (1 : AddChar (Additive G) ℂ) Finset.univ)
    rw [Finset.card_univ, AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm] at hh
    change ((Finset.univ.erase (1 : AddChar (Additive G) ℂ)).card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast hh
  have hTerm (χ : AddChar (Additive G) ℂ) (hχ : χ ∈ T) :
      ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖ ≤ (2 : ℝ) ^ S.card / (2 * m) := by
    have he := hEnergy χ (Finset.mem_erase.mp hχ).1
    change 4 * Real.log (2 * m) ≤ characterEnergy S g χ at he
    have hExp : Real.exp (-characterEnergy S g χ / 4) ≤ Real.exp (-Real.log (2 * m)) :=
      Real.exp_le_exp.mpr (by linarith only [he])
    rw [Real.exp_neg, Real.exp_log h2m] at hExp
    exact (character_product_norm_le_energy S g χ).trans
      (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hExp (by positivity))
  have hTotal : (∑ χ ∈ T, ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) ≤ (2 : ℝ) ^ S.card / 2 := calc
    _ ≤ ∑ _χ ∈ T, (2 : ℝ) ^ S.card / (2 * m) := Finset.sum_le_sum hTerm
    _ = (T.card : ℝ) * ((2 : ℝ) ^ S.card / (2 * m)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m * ((2 : ℝ) ^ S.card / (2 * m)) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = (2 : ℝ) ^ S.card / 2 := by field_simp
  change (∑ χ ∈ T, ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) + m < _
  change 2 * m < (2 : ℝ) ^ S.card at hSize
  linarith only [hTotal, hSize]

/-- A finite energy witness satisfying the starter conditions refutes the
literal correctness statements for all four original Booleans. -/
theorem not_correct_bools_of_starter_energy {a : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haS : a ∉ S)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (g : ℕ → G) (φ : G →* (ZMod ((a ^ 2 - 1) / 2))ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod ((a ^ 2 - 1) / 2)) = (p : ZMod ((a ^ 2 - 1) / 2)))
    (hEnergy : ∀ χ : AddChar (Additive G) ℂ, χ ≠ 1 →
      4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy S g χ)
    (hSize : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ S.card) :
    (¬ ∀ n, bpswWW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswWS n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSS n = true ↔ n.Prime) := by
  obtain ⟨J, hJS, hJ, hResidue, _, _⟩ :=
    NeutralSubsetFourierStarter.exists_starter_subset_bpswSS_of_fourier
      ha ha40 haS hPrime g φ hLabels (fourier_bound_of_character_energy S g hEnergy hSize)
  obtain ⟨hOdd, hCard, hS⟩ := SimultaneousNeighbours.starter_neighbour_hypotheses ha ha40
    (fun h => haS (hJS h)) hJ (fun p hp => hPrime p (hJS hp)) hResidue
  have hN : a * (∏ p ∈ J, p) = ∏ p ∈ insert a J, p := by
    rw [Finset.prod_insert (fun h => haS (hJS h))]
  exact SimultaneousNeighbours.not_correct_bools_of_simultaneous_neighbours hN hOdd hCard hS

end BPSW.NeutralSubsetEnergy

#check @BPSW.NeutralSubsetEnergy.character_product_norm_le_energy
#check @BPSW.NeutralSubsetEnergy.fourier_bound_of_character_energy
#check @BPSW.NeutralSubsetEnergy.not_correct_bools_of_starter_energy
#print axioms BPSW.NeutralSubsetEnergy.character_product_norm_le_energy
#print axioms BPSW.NeutralSubsetEnergy.fourier_bound_of_character_energy
#print axioms BPSW.NeutralSubsetEnergy.not_correct_bools_of_starter_energy
