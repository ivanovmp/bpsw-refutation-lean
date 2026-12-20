import BPSW.PoolResidue

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue

namespace BPSW.PoolWeighted

variable {X i D R : ℕ} {b : Base} {w : ℕ → Finset ℕ} {H : ℝ}

noncomputable def harmonic (b : Base) (i : ℕ) :=
  ∑ F ∈ (labels b i).powerset, rate b.p F / (modulus F:ℝ)

theorem bound (s : Data b w X) (hi : i ∈ b.I) :
    (∑ j ∈ b.I, PoolTrim.common w i j / shared (draw b) i j) ≤
      modulus (w i) / b.ρ + (2:ℝ)^(w i).card * X * harmonic b i := by
  rw [row b s.fair hi]
  have he : PoolTrim.common w i i = (modulus (w i):ℝ) := by
    simp [PoolTrim.common,modulus]
  rw [he,harmonic,Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun F hF => ?_)
  have hf := Finset.mem_powerset.mp hF
  exact (mul_le_mul_of_nonneg_left (weighted s hi hf)
    (nonneg b s.fair (hf.trans (small hi)))).trans_eq (by ring)

theorem price_bound (s : Data b w X) (hH : 0 ≤ H)
    (hc : ∀ i ∈ b.I, (w i).card ≤ D)
    (hr : ∀ i ∈ b.I, modulus (w i) ≤ R)
    (hh : ∀ i ∈ b.I, harmonic b i ≤ H) :
    cost (draw b) (PoolTrim.common w) ≤
      (b.I.card:ℝ) * ((R:ℝ)/b.ρ + (2:ℝ)^D * X * H) := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => (bound s hi).trans (add_le_add
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr i hi)) b.pos.le) ?_)
  refine (mul_le_mul_of_nonneg_left (hh i hi) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (hc i hi)) (Nat.cast_nonneg _)) hH

end BPSW.PoolWeighted

#check @BPSW.PoolWeighted.bound
#check @BPSW.PoolWeighted.price_bound
#print axioms BPSW.PoolWeighted.bound
#print axioms BPSW.PoolWeighted.price_bound
