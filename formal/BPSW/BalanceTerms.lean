import BPSW.BalanceWave
import BPSW.ShortLogMoment

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.BalanceTerms


open BPSW.BalanceWave BPSW.ShortJoin BPSW.MasterCrt

variable {q M : ℕ} {χ : DirichletCharacter ℂ q} {A : Family} {δ : ℝ} {z : ℂ}

private theorem wave_diff {n : ℕ} (hn : 0 < n) :
    HasDerivAt (fun y => wave χ y n) (wave χ z n * -↑(Real.log n)) z := by
  simp only [wave,if_neg hn.ne']
  have h := ((((hasDerivAt_id' z).neg).mul_const (↑(Real.log n):ℂ)).cexp).const_mul
    (χ (n : ZMod q))
  simpa only [Pi.neg_apply,neg_one_mul,mul_assoc] using! h

theorem diff (hp : ∀ F ∈ A, Primes F) :
    HasDerivAt (poly A χ)
      (∑ F ∈ A, (-1:ℂ)^F.card * (wave χ z (modulus F) * -↑(Real.log (modulus F)))) z := by
  exact HasDerivAt.fun_sum (A := fun F y => (-1:ℂ)^F.card * wave χ y (modulus F))
    (fun F hF => (wave_diff (Finset.prod_pos fun i hi => (hp F hF i hi).pos)).const_mul _)

private theorem atom {n : ℕ} (hn : 0 < n) (hu : n ≤ M) (hd : 0 ≤ δ)
    (hm : 2*δ*Real.log M ≤ Real.log 2) (hz : |z.re-1| ≤ 2*δ) :
    ‖wave χ z n‖ ≤ 2*(1/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have he : (1-z.re)*Real.log n ≤ Real.log 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hl) (le_trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hn' (Nat.cast_le.mpr hu))
        (by positivity : 0 ≤ 2*δ)) hm)
    linarith only [(abs_le.mp hz).1]
  rw [wave,if_neg hn.ne',norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.neg_re,mul_one_div,le_div_iff₀ hn']
  calc
    _ = Real.exp ((1-z.re)*Real.log n) := by
      rw [show (1-z.re)*Real.log n = -z.re*Real.log n + Real.log n by ring,
        Real.exp_add,Real.exp_log hn']
    _ ≤ _ := (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (by norm_num))

theorem bound (hp : ∀ F ∈ A, Primes F) (hu : level A M) (hd : 0 ≤ δ)
    (hm : 2*δ*Real.log M ≤ Real.log 2) (hz : |z.re-1| ≤ 2*δ) :
    ‖poly A χ z‖ ≤ 2*∑ F ∈ A, 1/(modulus F:ℝ) ∧
    ‖deriv (poly A χ) z‖ ≤ 2*∑ F ∈ A, ShortLogMoment.value F := by
  have ha (F) (hF : F ∈ A) := atom (χ:=χ) (n:=modulus F)
    (Finset.prod_pos fun i hi => (hp F hF i hi).pos) (hu F hF) hd hm hz
  constructor
  · rw [poly,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun F hF => ?_)
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact ha F hF
  rw [(diff hp).deriv,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun F hF => ?_)
  have hf : 0 < modulus F := Finset.prod_pos fun i hi => (hp F hF i hi).pos
  have hl := Real.log_nonneg (show (1:ℝ) ≤ modulus F by exact_mod_cast hf)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul,norm_neg,
    Complex.norm_real,Real.norm_of_nonneg hl,ShortLogMoment.value]
  exact (mul_le_mul_of_nonneg_right (ha F hF) hl).trans_eq (by ring)

theorem slope {g : ℂ → ℂ} {B : ℝ} (hg : Differentiable ℂ g)
    (hu : ∀ x : ℂ, |x.re-1| ≤ 2*δ → ‖deriv g x‖ ≤ B) (hz : |z.re-1| ≤ 2*δ) :
    ‖dslope g 1 z‖ ≤ B := by
  by_cases hn : z = 1
  · subst z
    rw [dslope_same]
    exact hu _ hz
  let S := {x : ℂ | |x.re-1| ≤ 2*δ}
  have hs : Convex ℝ S := by
    intro x hx y hy a b ha hb he
    change |x.re-1| ≤ 2*δ at hx
    change |y.re-1| ≤ 2*δ at hy
    change |(a • x + b • y).re - 1| ≤ 2*δ
    rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,
      show a*x.re+b*y.re-1 = a*(x.re-1)+b*(y.re-1) by linarith]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,he,one_mul])
  have ho : (1:ℂ) ∈ S := by
    simpa [S] using (abs_nonneg _).trans hz
  rw [dslope_of_ne _ hn,slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
  exact hs.norm_image_sub_le_of_norm_deriv_le (fun x _ => hg x) hu ho hz

end BPSW.BalanceTerms

#check @BPSW.BalanceTerms.diff
#check @BPSW.BalanceTerms.bound
#check @BPSW.BalanceTerms.slope
#print axioms BPSW.BalanceTerms.diff
#print axioms BPSW.BalanceTerms.bound
#print axioms BPSW.BalanceTerms.slope
