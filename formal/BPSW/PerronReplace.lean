import BPSW.PerronExtract
import BPSW.PerronTime
import BPSW.PerronPower
import BPSW.ShiftTriangle
import BPSW.SlotPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronReplace


open scoped ArithmeticFunction
open BPSW.MassConvolution BPSW.TwistSeries BPSW.PerronTime

variable {b H A C w f : ℕ} {δ : ℝ} {B : ℂ → ℂ} {g : ℕ → ℝ}
  {χ : DirichletCharacter ℂ f} {k : ℤ}

noncomputable def coeff (g : ℕ → ℝ) (χ : DirichletCharacter ℂ f) (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ↑(Λ n - g n) * χ n * spin (-t) n

noncomputable def error (w : ℕ) (g : ℕ → ℝ) (n : ℕ) :=
  |g n - U w n (SlotPrice.C w)|

theorem point {n : ℕ} (hH : 0 < H) (hn : 0 < n) :
    ‖(ShiftTriangle.delta w (SlotPrice.C w) n:ℂ) * SignalPhase.rot (ArcTask.period b) H k n *
      χ n - spin (time b k) H * coeff g χ (time b k) n‖ ≤ |Λ n - P w n| + error w g n := by
  let r := (P w n - Λ n) + (g n - U w n (SlotPrice.C w))
  rw [PerronTime.rot hH hn,coeff,if_neg hn.ne']
  simp only [ShiftTriangle.delta,Pi.sub_apply]
  rw [show (↑(P w n - U w n (SlotPrice.C w)):ℂ) * (spin (time b k) H * spin (-time b k) n) *
        χ n - spin (time b k) H * (↑(Λ n - g n) * χ n * spin (-time b k) n) =
      (r:ℂ) * χ n * spin (time b k) H * spin (-time b k) n by unfold r; push_cast; ring]
  rw [norm_mul,norm_mul,norm_mul,norm_spin,norm_spin,mul_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans ?_
  unfold r error
  rw [abs_sub_comm (Λ n)]
  exact abs_add_le _ _

private theorem price (hb : 2 ≤ b) :
    H/(b:ℝ)^242 + 20*H/(b:ℝ)^1000 + H/(b:ℝ)^242 ≤ H/(b:ℝ)^240 := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have h : (20:ℝ) ≤ (b:ℝ)^758 :=
    (by norm_num : (20:ℝ) ≤ 2^5).trans ((pow_le_pow_left₀ (by norm_num) hb' 5).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  have he : 20*H/(b:ℝ)^1000 ≤ H/(b:ℝ)^242 := by
    rw [show 1000 = 758+242 by decide,pow_add,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm (H:ℝ)]; exact mul_le_mul_of_nonneg_right h (by positivity))) (by positivity)
  have hc : 3*(H/(b:ℝ)^242) ≤ H/(b:ℝ)^240 := by
    rw [show 242 = 2+240 by decide,pow_add,← div_div,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm (H:ℝ)]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
      (by positivity)
  linarith only [he,hc]

theorem bound (h : PerronExtract.Setup b H δ (coeff g χ (time b k)) B (error w g))
    (hsize : b^1000 ≤ H) (hw : w < H) (ha : H ≤ A) (hac : A < C) (hc : C ≤ 2*H) :
    ‖∑ n ∈ Finset.Ioc A C, (ShiftTriangle.delta w (SlotPrice.C w) n:ℂ) *
        SignalPhase.rot (ArcTask.period b) H k n * χ n‖ ≤ H/(b:ℝ)^240 := by
  let S := Finset.Ioc A C
  let F (n : ℕ) := (ShiftTriangle.delta w (SlotPrice.C w) n:ℂ) *
        SignalPhase.rot (ArcTask.period b) H k n * χ n
  let G := coeff g χ (time b k)
  let u := spin (time b k) H
  have he : ∑ n ∈ S, error w g n ≤ 20*H/(b:ℝ)^1000 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => h.data.pos n)) h.data.sum
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have h₁ : ‖(∑ n ∈ S, F n) - u * ∑ n ∈ S, G n‖ ≤ H/(b:ℝ)^242 + 20*H/(b:ℝ)^1000 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n hn =>
      point (w:=w) (g:=g) (χ:=χ) (k:=k) (b:=b) h.range
        (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1))).trans ?_)
    rw [Finset.sum_add_distrib]
    exact add_le_add (PerronPower.bound h.size hsize hw ha hc h.top) he
  have h₂ : ‖u * ∑ n ∈ S, G n‖ ≤ H/(b:ℝ)^242 := by
    rw [norm_mul,norm_spin,one_mul]
    exact PerronExtract.bound h ha hac hc
  have hi := norm_add_le ((∑ n ∈ S, F n) - u * ∑ n ∈ S, G n) (u * ∑ n ∈ S, G n)
  rw [sub_add_cancel] at hi
  exact hi.trans ((add_le_add h₁ h₂).trans (price h.size))

end BPSW.PerronReplace

#check @BPSW.PerronReplace.point
#check @BPSW.PerronReplace.bound
#print axioms BPSW.PerronReplace.point
#print axioms BPSW.PerronReplace.bound
