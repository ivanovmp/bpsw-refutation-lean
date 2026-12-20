import BPSW.MassClass

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.PrimeMask BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkModel

noncomputable def g (P : Finset ℕ) (p : ℕ) : ℝ :=
  (if p ∈ P then 2 else 1) * inv p

noncomputable def E (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 1/((p:ℝ)-1))

private theorem factor (p : ℕ) (hp : 5 ≤ p) :
    1 - 2*inv p = (1 - inv p)*(1 - 1/((p:ℝ)-1)) := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (p:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h1 : (p:ℝ)-1 ≠ 0 := ne_of_gt (by linarith)
  unfold inv
  field_simp [h0, h1]
  ring

theorem model_eq {P : Finset ℕ} {z : ℕ} (hsub : P ⊆ mask 1 z)
    (hP : ∀ p ∈ P, 5 ≤ p) :
    model (mask 1 z) (g P) = MassClass.V z * E P := by
  let S := mask 1 z
  let f (p : ℕ) := if p ∈ P then 1 - 1/((p:ℝ)-1) else 1
  have hfilter : S.filter (fun p => p ∈ P) = P := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hp => ⟨hsub hp, hp⟩⟩
  have he : E P = ∏ p ∈ S, f p := by
    unfold f
    rw [← Finset.prod_filter, hfilter, E]
  change model S (g P) = model S inv * E P
  rw [he, model, model, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ P
  · simpa only [g, f, if_pos hp] using factor p (hP p hp)
  · simp only [g, f, if_neg hp, one_mul, mul_one]

theorem limits {P : Finset ℕ} {z p : ℕ} (hP : ∀ q ∈ P, 5 ≤ q) (hp : p ∈ mask 1 z) :
    0 ≤ g P p ∧ g P p ≤ 1/2 ∧ g P p ≤ 3/(p:ℝ) := by
  by_cases h : p ∈ P
  · have hp5 : (5:ℝ) ≤ p := by exact_mod_cast (hP p h)
    have hp0 : (0:ℝ) < p := by linarith
    rw [g, if_pos h, inv, ← mul_div_assoc, mul_one]
    exact ⟨div_nonneg (by norm_num) hp0.le,
      (div_le_iff₀ hp0).mpr (by linarith),
      div_le_div_of_nonneg_right (by norm_num) hp0.le⟩
  · simpa only [g, if_neg h, one_mul] using PrimeMask.limits hp

theorem E_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, 5 ≤ p) : 0 ≤ E P := by
  unfold E
  refine Finset.prod_nonneg fun p hp => ?_
  have h : (5:ℝ) ≤ p := by exact_mod_cast (hP p hp)
  exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))

end BPSW.MarkModel

#check @BPSW.MarkModel.model_eq
#check @BPSW.MarkModel.limits
#check @BPSW.MarkModel.E_nonneg
#print axioms BPSW.MarkModel.model_eq
#print axioms BPSW.MarkModel.limits
#print axioms BPSW.MarkModel.E_nonneg
