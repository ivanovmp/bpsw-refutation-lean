import BPSW.BalancePack
import BPSW.PerronReplace

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction

namespace BPSW.BalanceLocal

private theorem log_le {b H n : ℕ} (hb : 2 ≤ b) (ht : 2*H ≤ 2^b)
    (hn : 0 < n) (hu : n ≤ 6*H) : Real.log (n : ℝ) ≤ 3*(b : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have htop : n ≤ 3*2^b := by
    exact hu.trans ((show 6*H = 3*(2*H) by ring).trans_le (Nat.mul_le_mul_left 3 ht))
  have htopR : (n : ℝ) ≤ 3*(2 : ℝ)^b := by exact_mod_cast htop
  calc
    _ ≤ Real.log (3*(2 : ℝ)^b) := Real.log_le_log hnR htopR
    _ = Real.log 3 + (b : ℝ)*Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 3*(b : ℝ) := by
      have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      have h₂ := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) b) SieveDyadic.log_bounds.2
      linarith only [hbR, h₃, h₂]

theorem data {b H M w q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {t e : ℝ} {B : ℂ → ℂ} (a : ShortPair.Pack (PrimeMask.mask 1 w) M w)
    (hb : 2 ≤ b) (hw : 1 < w) (ha : ShortRange.Valid a)
    (he : ShortPair.Error a PrimeModel.inv e) (he₀ : 0 ≤ e)
    (he₁ : e ≤ 1/(b : ℝ)^1000) (ht : 2*H ≤ 2^b)
    (hc : 1/MassClass.V w ≤ (b : ℝ))
    (hm : (M : ℝ)*w/MassClass.V w ≤ (H : ℝ)/(b : ℝ)^1000)
    (hi : PerronRight.Input (PerronReplace.coeff (BalancePack.smooth a) χ t) B (1+1/(b : ℝ)))
    (hs : (∑' n, PerronRight.mass (PerronReplace.coeff (BalancePack.smooth a) χ t)
      (1+1/(b : ℝ)) n) ≤ 6*(b : ℝ)) :
    PerronEnvelope.Data b H (1+1/(b : ℝ)) (PerronReplace.coeff (BalancePack.smooth a) χ t) B
      (PerronReplace.error w (BalancePack.smooth a)) := by
  refine ⟨hi, hs, fun n => abs_nonneg _, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn₀, hn₁⟩ := Finset.mem_Icc.mp hn
    have hΛ₀ : 0 ≤ Λ n := vonMangoldt_nonneg
    have hΛ : Λ n ≤ 3*(b : ℝ) := vonMangoldt_le_log.trans (log_le hb ht hn₀ hn₁)
    have hU : MassConvolution.U w n (SlotPrice.C w) ≤ (b : ℝ) := by
      unfold MassConvolution.U
      split
      · exact hc
      · positivity
    have hSmooth : BalancePack.smooth a n ≤ (b : ℝ) +
        PerronReplace.error w (BalancePack.smooth a) n := by
      unfold PerronReplace.error
      linarith only [hU, le_abs_self (BalancePack.smooth a n -
        MassConvolution.U w n (SlotPrice.C w))]
    have hSmooth₀ := BalancePack.nonneg a ha n
    rw [PerronReplace.coeff, if_neg (Nat.ne_of_gt hn₀), norm_mul, TwistSeries.norm_spin,
      mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans ?_
    exact abs_le.mpr ⟨by linarith only [hΛ₀, hSmooth],
      by linarith only [hΛ, hSmooth₀, show 0 ≤ PerronReplace.error w (BalancePack.smooth a) n
        from abs_nonneg _, Nat.cast_nonneg (α := ℝ) b]⟩
  · have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hpow : (2 : ℝ) ≤ (b : ℝ)^1000 := hbR.trans (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by linarith only [hbR] : (1 : ℝ) ≤ b)
        (by decide : 1 ≤ 1000)))
    have he₂ : e ≤ 1/2 := he₁.trans (one_div_le_one_div_of_le (by norm_num) hpow)
    have heSum := BalancePack.bound a hw ha he he₀ he₂ (6*H)
    push_cast at heSum
    have hE := mul_le_mul_of_nonneg_right he₁ (show 0 ≤ 18*(H : ℝ) by positivity)
    change (∑ n ∈ Finset.Icc 1 (6*H), |BalancePack.smooth a n -
      MassConvolution.U w n (SlotPrice.C w)|) ≤ _
    refine heSum.trans (calc
      _ = e*(18*(H : ℝ)) + 2*((M : ℝ)*w/MassClass.V w) := by ring
      _ ≤ (1/(b : ℝ)^1000)*(18*(H : ℝ)) + 2*((H : ℝ)/(b : ℝ)^1000) :=
        add_le_add hE (mul_le_mul_of_nonneg_left hm (by norm_num))
      _ = _ := by ring)

end BPSW.BalanceLocal

#check @BPSW.BalanceLocal.data
#print axioms BPSW.BalanceLocal.data
