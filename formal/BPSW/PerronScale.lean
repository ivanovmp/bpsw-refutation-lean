import BPSW.TwistPrice
import BPSW.TwistBudget

set_option Elab.async false
set_option maxHeartbeats 850000

open Filter

namespace BPSW.PerronScale

private theorem log_height {b d H : ℕ} (hd : 0 < d) (hb : 2*d ≤ b)
    (hH : 2^(b/d) ≤ H) : (b:ℝ)/(4*(d:ℝ)) ≤ Real.log H := by
  let k := b/d
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hrem : b < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  have hbk : b ≤ 2*d*k := calc
    _ ≤ (k+1)*d := hrem.le
    _ ≤ (2*k)*d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hbkR : (b:ℝ) ≤ 2*(d:ℝ)*(k:ℝ) := by exact_mod_cast hbk
  calc
    _ ≤ (k:ℝ)/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hbkR]
    _ = (k:ℝ)*(1/2) := by ring
    _ ≤ (k:ℝ)*Real.log 2 := mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1 (Nat.cast_nonneg _)
    _ = Real.log (↑((2:ℕ)^k):ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ _ := Real.log_le_log (by positivity) (by exact_mod_cast hH)

theorem eventual {d : ℕ} (hd : 8 ≤ d) :
    ∀ᶠ b : ℕ in atTop,
      let δ := TwistPrice.width (10000*d) b
      2 ≤ b ∧ 1/(b:ℝ) ≤ δ ∧ δ ≤ 1/4 ∧
        ∀ H : ℕ, 2^(b/d) ≤ H → 1000*Real.log b ≤ δ*Real.log H ∧ b^1000 ≤ H := by
  let D := 10000*d
  have hd₀ : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hd₀
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
  filter_upwards [TwistBudget.eventual D hD, eventually_ge_atTop (2*d)] with b hbudget hbD
  have hb : 2 ≤ b := by omega
  have hbR : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  change 2 ≤ Real.log b ∧ (TwistPrice.radius D b)^2*(b:ℝ) ≤ 1 at hbudget
  obtain ⟨hl, hRcap⟩ := hbudget
  let δ := TwistPrice.width D b
  let R := TwistPrice.radius D b
  change 2 ≤ b ∧ 1/(b:ℝ) ≤ δ ∧ δ ≤ 1/4 ∧
    ∀ H : ℕ, 2^(b/d) ≤ H → 1000*Real.log b ≤ δ*Real.log H ∧ b^1000 ≤ H
  obtain ⟨hδ₀, hRlo, _, _, _⟩ := TwistPrice.size hD hb hl
  change 0 < δ at hδ₀
  change 101*(2000*δ) < R at hRlo
  have h4 : 4*δ ≤ R := by linarith only [hRlo, hδ₀]
  have hR₀ : 0 ≤ R := (mul_nonneg (by norm_num) hδ₀.le).trans h4
  have hRsq : R^2 ≤ 1 := (le_mul_of_one_le_right (sq_nonneg R) hb₁).trans hRcap
  have hR₁ : R ≤ 1 := (sq_le_sq₀ hR₀ (show (0:ℝ) ≤ 1 by norm_num)).mp (by simpa only [one_pow] using hRsq)
  have hδ₁ : δ ≤ 1/4 := by linarith only [h4, hR₁]
  have hl₀ : 0 ≤ Real.log b := (by norm_num : (0:ℝ) ≤ 2).trans hl
  have hδlo : 1/(b:ℝ) ≤ δ := by
    apply (div_le_iff₀ hbR).mpr
    calc
      _ ≤ Real.log b := by linarith only [hl]
      _ ≤ (D:ℝ)*Real.log b := le_mul_of_one_le_left hl₀ hDR
      _ = δ*(b:ℝ) := (div_mul_cancel₀ _ hbR.ne').symm
  refine ⟨hb, hδlo, hδ₁, ?_⟩
  intro H hH
  have hlog := log_height hd₀ hbD hH
  have hscale : δ*((b:ℝ)/(4*(d:ℝ))) = 2500*Real.log b := calc
    _ = ((D:ℝ)*Real.log b)/(4*(d:ℝ)) := by
      unfold δ TwistPrice.width
      rw [← mul_div_assoc, div_mul_cancel₀ _ hbR.ne']
    _ = _ := by
      apply (div_eq_iff (by positivity : 4*(d:ℝ) ≠ 0)).mpr
      dsimp [D]
      push_cast
      ring
  have hdec : 1000*Real.log b ≤ δ*Real.log H := calc
    _ ≤ 2500*Real.log b := mul_le_mul_of_nonneg_right (by norm_num) hl₀
    _ = δ*((b:ℝ)/(4*(d:ℝ))) := hscale.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hδ₀.le
  refine ⟨hdec, ?_⟩
  have hlog₀ : 0 ≤ Real.log H := (div_nonneg hbR.le (by positivity)).trans hlog
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H from (Nat.pow_pos (by decide : 0 < 2)).trans_le hH)
  have he := Real.exp_le_exp.mpr (hdec.trans
    (mul_le_of_le_one_left hlog₀ (hδ₁.trans (by norm_num : (1:ℝ)/4 ≤ 1))))
  rw [show (1000:ℝ) = ↑(1000:ℕ) by norm_num, Real.exp_nat_mul,
    Real.exp_log hbR, Real.exp_log hH₀] at he
  exact_mod_cast he

end BPSW.PerronScale

#check @BPSW.PerronScale.eventual
#print axioms BPSW.PerronScale.eventual