import BPSW.NeutralSubsetPrune
import BPSW.NeutralSubsetMoment
import Mathlib.Algebra.Ring.GeomSum

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.NeutralSubsetPruneMoment

open NeutralSubsetEnergy (characterEnergy)
open NeutralSubsetMoment (geom_moment_lower character_energy_ge_of_moment)

variable {ι G : Type*} [CommGroup G] [Fintype G]

/-- Every label outside the kernel of a character killed by a positive power
at most K contributes at least the reciprocal of twice K squared to its
energy. -/
theorem character_support_le_of_pow_eq_one (T : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) {d K : ℕ} (hd : 0 < d) (hdK : d ≤ K)
    (hPow : χ ^ d = 1) :
    ((T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card : ℝ) ≤
      2 * (K : ℝ) ^ 2 * characterEnergy T g χ := by
  let z (i : ι) : ℂ := χ (Additive.ofMul (g i))
  let A := T.filter fun i => z i ≠ 1
  let δ (i : ι) : ℝ := 1 - (z i).re
  have hδ (i : ι) : 0 ≤ δ i := by
    have hz : ‖z i‖ = 1 := χ.norm_apply _
    exact sub_nonneg.mpr ((Complex.re_le_norm (z i)).trans_eq hz)
  have hD : 0 < (d : ℝ) ^ 2 := by positivity
  have hDK : (d : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdK) 2
  have hTerm (i : ι) (hi : i ∈ A) : 1 ≤ 2 * (K : ℝ) ^ 2 * δ i := by
    have hzi : z i ≠ 1 := (Finset.mem_filter.mp hi).2
    have hPower : z i ^ d = 1 := by
      simpa only [AddChar.pow_apply, AddChar.one_apply] using
        DFunLike.congr_fun hPow (Additive.ofMul (g i))
    have hSum : (∑ j ∈ Finset.range d, z i ^ j) = 0 := by
      have h := geom_sum_mul (z i) d
      rw [hPower, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hzi)
    have hLocal := geom_moment_lower (z i) (χ.norm_apply _) d
    rw [hSum, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hLocal
    change (d : ℝ) ^ 2 - 2 * (d : ℝ) ^ 4 * δ i ≤ 0 at hLocal
    have hNonneg : 0 ≤ (d : ℝ) ^ 2 * (2 * (d : ℝ) ^ 2 * δ i - 1) := by
      nlinarith only [hLocal]
    have hBound := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hD).mp hNonneg)
    have hScale := mul_le_mul_of_nonneg_right hDK (hδ i)
    linarith only [hBound, hScale]
  have hRestrict : (∑ i ∈ A, δ i) ≤ characterEnergy T g χ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hδ i)
  change (A.card : ℝ) ≤ _
  calc
    (A.card : ℝ) = ∑ _i ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ A, (2 * (K : ℝ) ^ 2 * δ i) := Finset.sum_le_sum hTerm
    _ = 2 * (K : ℝ) ^ 2 * ∑ i ∈ A, δ i := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hRestrict (by positivity)

/-- For characters of order greater than K, moment bounds on finite
supersets suffice for the pruning criterion. The auxiliary labels must
agree with the character on the original set. -/
theorem exists_neutral_subset_of_pruned_moment_supersets
    (S : Finset ι) (g : ι → G) (m k B K : ℕ) (hK : 0 < K)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hBudget : 2 * (K : ℝ) ^ 2 * (4 * Real.log (2 * (Fintype.card G : ℝ))) ≤ (B : ℝ))
    (hMoment : ∀ χ : AddChar (Additive G) ℂ, (∀ d : ℕ, 0 < d → d ≤ K → χ ^ d ≠ 1) →
      ∃ (U : Finset ι) (z : ι → ℂ), S ⊆ U ∧
        (∀ i ∈ S, z i = χ (Additive.ofMul (g i))) ∧
          (∑ i ∈ U, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2) ≤
            (K : ℝ) ^ 2 * (m : ℝ) -
              2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ)))) :
    ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, g i) = 1 := by
  apply NeutralSubsetPrune.exists_neutral_subset_of_low_energy_support S g m k B
    hGroup hSize hGrowth
  intro T hTS hmT χ hLow
  by_cases hShort : ∃ d : ℕ, 0 < d ∧ d ≤ K ∧ χ ^ d = 1
  · obtain ⟨d, hd, hdK, hPow⟩ := hShort
    have hSupport := character_support_le_of_pow_eq_one T g χ hd hdK hPow
    have hCoeff : 0 < 2 * (K : ℝ) ^ 2 := by positivity
    have hScale := mul_le_mul_of_nonneg_left hLow.le hCoeff.le
    exact_mod_cast hSupport.trans (hScale.trans hBudget)
  · obtain ⟨U, z, hSU, hZ, hUpper⟩ :=
      hMoment χ (fun d hd hdK hPow => hShort ⟨d, hd, hdK, hPow⟩)
    have hCard : (m : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hmT
    have hScale := mul_le_mul_of_nonneg_left hCard (sq_nonneg (K : ℝ))
    have hEnergy := character_energy_ge_of_moment T U g χ z K
      (4 * Real.log (2 * (Fintype.card G : ℝ))) (hTS.trans hSU)
      (fun i hi => hZ i (hTS hi)) hK (hUpper.trans (sub_le_sub_right hScale _))
    exact (not_lt_of_ge hEnergy hLow).elim

/-- A moment bound on the original set, for characters of order greater
than K, gives a nonempty neutral subset after pruning. -/
theorem exists_neutral_subset_of_pruned_moment
    (S : Finset ι) (g : ι → G) (m k B K : ℕ) (hK : 0 < K)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hBudget : 2 * (K : ℝ) ^ 2 * (4 * Real.log (2 * (Fintype.card G : ℝ))) ≤ (B : ℝ))
    (hMoment : ∀ χ : AddChar (Additive G) ℂ, (∀ d : ℕ, 0 < d → d ≤ K → χ ^ d ≠ 1) →
      (∑ i ∈ S, ‖∑ j ∈ Finset.range K, χ (Additive.ofMul (g i)) ^ j‖ ^ 2) ≤
        (K : ℝ) ^ 2 * (m : ℝ) -
          2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ)))) :
    ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, g i) = 1 := by
  apply exists_neutral_subset_of_pruned_moment_supersets S g m k B K hK
    hGroup hSize hGrowth hBudget
  intro χ hχ
  exact ⟨S, fun i => χ (Additive.ofMul (g i)), Finset.Subset.rfl, fun _ _ => rfl, hMoment χ hχ⟩

/-- The starter hypotheses and the pruning moment bound give a common
composite witness against all four original Boolean correctness claims. -/
theorem not_correct_bools_of_starter_pruned_moment {a : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haS : a ∉ S)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (g : ℕ → G) (φ : G →* (ZMod ((a ^ 2 - 1) / 2))ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod ((a ^ 2 - 1) / 2)) = (p : ZMod ((a ^ 2 - 1) / 2)))
    (m k B K : ℕ) (hK : 0 < K)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hBudget : 2 * (K : ℝ) ^ 2 * (4 * Real.log (2 * (Fintype.card G : ℝ))) ≤ (B : ℝ))
    (hMoment : ∀ χ : AddChar (Additive G) ℂ, (∀ d : ℕ, 0 < d → d ≤ K → χ ^ d ≠ 1) →
      (∑ i ∈ S, ‖∑ j ∈ Finset.range K, χ (Additive.ofMul (g i)) ^ j‖ ^ 2) ≤
        (K : ℝ) ^ 2 * (m : ℝ) -
          2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ)))) :
    (¬ ∀ n, bpswWW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswWS n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSS n = true ↔ n.Prime) := by
  obtain ⟨J, hJS, hJ, hNeutral⟩ :=
    exists_neutral_subset_of_pruned_moment S g m k B K hK hGroup hSize hGrowth hBudget hMoment
  let M := (a ^ 2 - 1) / 2
  let ρ : G →* ZMod M := (Units.coeHom (ZMod M)).comp φ
  have hReduce : ((∏ p ∈ J, p : ℕ) : ZMod M) = 1 := calc
    ((∏ p ∈ J, p : ℕ) : ZMod M) = ∏ p ∈ J, (p : ZMod M) := Nat.cast_prod (fun p : ℕ => p) J
    _ = ∏ p ∈ J, ρ (g p) := Finset.prod_congr rfl fun p hp => (hLabels p (hJS hp)).symm
    _ = ρ (∏ p ∈ J, g p) := (map_prod ρ g J).symm
    _ = 1 := by rw [hNeutral, map_one]
  have hResidue : (∏ p ∈ J, p) ≡ 1 [MOD M] :=
    (ZMod.natCast_eq_natCast_iff _ 1 M).mp (by simpa only [Nat.cast_one] using hReduce)
  obtain ⟨hOdd, hCard, hS⟩ := SimultaneousNeighbours.starter_neighbour_hypotheses ha ha40
    (fun h => haS (hJS h)) hJ (fun p hp => hPrime p (hJS hp)) hResidue
  have hN : a * (∏ p ∈ J, p) = ∏ p ∈ insert a J, p := by
    rw [Finset.prod_insert (fun h => haS (hJS h))]
  exact SimultaneousNeighbours.not_correct_bools_of_simultaneous_neighbours hN hOdd hCard hS

end BPSW.NeutralSubsetPruneMoment

#check @BPSW.NeutralSubsetPruneMoment.character_support_le_of_pow_eq_one
#check @BPSW.NeutralSubsetPruneMoment.exists_neutral_subset_of_pruned_moment_supersets
#check @BPSW.NeutralSubsetPruneMoment.exists_neutral_subset_of_pruned_moment
#check @BPSW.NeutralSubsetPruneMoment.not_correct_bools_of_starter_pruned_moment
#print axioms BPSW.NeutralSubsetPruneMoment.character_support_le_of_pow_eq_one
#print axioms BPSW.NeutralSubsetPruneMoment.exists_neutral_subset_of_pruned_moment_supersets
#print axioms BPSW.NeutralSubsetPruneMoment.exists_neutral_subset_of_pruned_moment
#print axioms BPSW.NeutralSubsetPruneMoment.not_correct_bools_of_starter_pruned_moment
