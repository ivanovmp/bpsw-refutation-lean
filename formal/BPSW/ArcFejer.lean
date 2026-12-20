import BPSW.ArcSin

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators ComplexConjugate

namespace BPSW.ArcFejer

noncomputable def L (m : ℕ) (θ : ℝ) : ℝ :=
  ‖∑ j ∈ Finset.range m, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))‖^2 / (m:ℝ)

theorem nonneg (m : ℕ) (θ : ℝ) : 0 ≤ L m θ :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem le_length (m : ℕ) (θ : ℝ) : L m θ ≤ (m : ℝ) := by
  by_cases hm : m = 0
  · subst m
    simp [L]
  unfold L
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).mpr
  rw [← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (ArcSin.length θ m) 2

theorem weighted (m : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1/2) :
    4*|θ|^2 * L m θ ≤ 1/(m:ℝ) := by
  let S := ∑ j ∈ Finset.range m, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))
  change 4*|θ|^2*(‖S‖^2/(m:ℝ)) ≤ 1/(m:ℝ)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = (2*|θ| * ‖S‖)^2 := by ring
    _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (by positivity) (ArcSin.weighted hθ m) 2
    _ = 1 := one_pow 2

theorem expand (m : ℕ) (θ : ℝ) :
    (L m θ : ℂ) = (∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*((j:ℂ)-(j':ℂ)))) / (m:ℂ) := by
  let k := 2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)
  let f (j : ℕ) := Complex.exp (k*(j:ℂ))
  change (↑(‖∑ j ∈ Finset.range m, f j‖^2 / (m:ℝ)) : ℂ) =
    (∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, Complex.exp (k*((j:ℂ)-(j':ℂ)))) / (m:ℂ)
  have hc (j : ℕ) : conj (f j) = Complex.exp (-(k*(j:ℂ))) := by
    unfold f
    rw [← Complex.exp_conj]
    congr 1
    unfold k
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    ring
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, ← Complex.mul_conj',
    map_sum, Finset.sum_mul]
  apply congrArg (fun z : ℂ => z/(m:ℂ))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [hc]
  change Complex.exp (k*(j:ℂ)) * Complex.exp (-(k*(j':ℂ))) = _
  rw [← Complex.exp_add]
  congr 1
  ring

end BPSW.ArcFejer

#check @BPSW.ArcFejer.nonneg
#check @BPSW.ArcFejer.le_length
#check @BPSW.ArcFejer.weighted
#check @BPSW.ArcFejer.expand
#print axioms BPSW.ArcFejer.nonneg
#print axioms BPSW.ArcFejer.le_length
#print axioms BPSW.ArcFejer.weighted
#print axioms BPSW.ArcFejer.expand
