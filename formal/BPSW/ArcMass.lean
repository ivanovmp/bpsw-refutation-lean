import BPSW.ArcLower

set_option Elab.async false
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.ArcMass

variable {ι : Type*} [Fintype ι]

private theorem pair (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) {q : ℕ} {D : ℝ}
    (h : ∀ l : ℕ, 0 < l → l < q → ‖∑ i, z i ^ l‖ ≤ D)
    {a b : ℕ} (ha : a < q) (hb : b < q) (hne : a ≠ b) :
    ‖∑ i, z i ^ a * conj (z i ^ b)‖ ≤ D := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hh := h (b - a) (by omega) (by omega)
    rw [← Complex.norm_conj, map_sum]
    simp_rw [map_mul, starRingEnd_self_apply]
    have eq (i : ι) : conj (z i ^ a) * z i ^ b = z i ^ (b - a) :=
      (mul_comm _ _).trans (ArcLower.power_pair _ (hz i) hab.le)
    simp_rw [eq]
    exact hh
  · have eq (i : ι) := ArcLower.power_pair _ (hz i) hba.le
    simp_rw [eq]
    exact h (a - b) (by omega) (by omega)

/-- Small power sums up to q-1 limit the number of points close to any
unit center. The radius is measured using the complex norm. -/
theorem card_le (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) {q : ℕ}
    (hq : 0 < q) (h : ∀ l : ℕ, 0 < l → l < q →
      ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (w : ℂ) (hw : ‖w‖ = 1) (U : Finset ι)
    (hu : ∀ i ∈ U, (q : ℝ) * ‖z i - w‖ ≤ 1 / 10) :
    (U.card : ℝ) * q ≤ 4 * (Fintype.card ι : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have upper := ConductorGram.energy_le (Finset.range q) Finset.univ
    (fun j i => z i ^ j) (fun j => conj w ^ j)
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (fun j _ => by simp [norm_pow, hw])
    (fun j _ i _ => by simp [norm_pow, hz])
    (fun _ ha _ hb he => pair z hz h (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) he)
  rw [Finset.card_range, Finset.card_univ] at upper
  have lo : (U.card : ℝ) * ((q : ℝ) ^ 2 / 2) ≤
      ∑ i, ‖∑ j ∈ Finset.range q, conj w ^ j * z i ^ j‖ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum (s := U)
      (fun i hi => ArcLower.lower (hz i) hw (hu i hi))) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      sq_nonneg _
  have aux : (q : ℝ) * ((Fintype.card ι : ℝ) / (q : ℝ) ^ 2) ≤ Fintype.card ι := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), sq, ← mul_assoc, mul_comm (q : ℝ)]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq)
  have he := (lo.trans upper).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl aux) hq'.le)
  apply le_of_mul_le_mul_right _ hq'
  linarith

end BPSW.ArcMass

#check @BPSW.ArcMass.card_le
#print axioms BPSW.ArcMass.card_le
