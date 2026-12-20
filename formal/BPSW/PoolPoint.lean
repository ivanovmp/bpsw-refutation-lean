import BPSW.PoolCoins
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.HitPool BPSW.PoolCoins

namespace BPSW.PoolPoint

variable {ι : Type*} {I : Finset ι} {w : ι → Finset ℕ}
    {a h G ρ : ℝ} {r z : ℕ}

theorem point (I : Finset ι) (w : ι → Finset ℕ) (ha : 0 < a) (hh : 1 ≤ h)
    (hr : 0 < r) :
    0 < coin I w a h r ∧ 1 / coin I w a h r ≤ (h^2/a) * r := by
  have hp : 0 < h := by linarith
  have hl : 0 < extra a h r := by unfold extra; positivity
  have he : extra a h r ≤ coin I w a h r :=
    le_add_of_nonneg_left (by unfold main; positivity)
  exact ⟨hl.trans_le he,(one_div_le_one_div_of_le hl he).trans_eq (by unfold extra; field_simp)⟩

theorem feasible (I : Finset ι) (w : ι → Finset ℕ) (ha : 0 < a) (i : ι)
    (hr : ∀ r ∈ w i, 0 < r)
    (hh : 2*ρ*(∏ r ∈ w i, (r:ℝ)) ≤ (a/h^2)^(w i).card) :
    2*ρ ≤ ∏ r ∈ w i, coin I w a h r := by
  calc
    _ ≤ ∏ r ∈ w i, extra a h r := by
      unfold extra
      rw [Finset.prod_div_distrib,Finset.prod_const]
      exact (le_div_iff₀ (Finset.prod_pos fun i hi => Nat.cast_pos.mpr (hr i hi))).mpr hh
    _ ≤ _ := Finset.prod_le_prod (fun r _ => by unfold extra; positivity)
      (fun r _ => le_add_of_nonneg_left (by unfold main; positivity))

theorem price (hn : 0 < I.card) (ha : 0 < a) (hh : 1 ≤ h) (hr : 0 < r)
    (hg : (links I w r:ℝ) * r ≤ G * I.card) :
    coin I w a h r * r ≤ a*(G+1) := by
  have hm : main I w a r * r ≤ a*G := by
    unfold main
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ a/I.card)).trans_eq (by field_simp)
  have he : extra a h r * r ≤ a := by
    rw [extra,div_mul_cancel₀ _ (by positivity)]
    exact div_le_self ha.le (one_le_pow₀ hh)
  rw [coin,add_mul,mul_add,mul_one]
  exact add_le_add hm he

theorem upper (hn : 0 < I.card) (ha : 0 < a) (hh : 1 ≤ h) (hz : 0 < z) (hr : z ≤ r)
    (hg : (links I w r:ℝ) * r ≤ G * I.card)
    (hsmall : 2*(a*(G+1)) ≤ (z:ℝ)^(11/100:ℝ)) :
    coin I w a h r ≤ a*(G+1)/z ∧ 2*coin I w a h r ≤ (r:ℝ)^(-89/100:ℝ) ∧
    coin I w a h r ≤ 1 := by
  have hp := hz.trans_le hr
  have hc := (point I w ha hh hp).1
  have he := price hn ha hh hp hg
  have hx : 2*coin I w a h r ≤ (r:ℝ)^(-89/100:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < r)
    rw [← Real.rpow_add_one (by positivity : (r:ℝ) ≠ 0),
      show (-89/100:ℝ)+1 = 11/100 by norm_num,mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans
      (hsmall.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hr) (by norm_num)))
  refine ⟨(le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) hc.le).trans he),hx,?_⟩
  have hl := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp : (1:ℝ) ≤ r)
    (by norm_num : (-89/100:ℝ) ≤ 0)
  linarith

end BPSW.PoolPoint

#check @BPSW.PoolPoint.point
#check @BPSW.PoolPoint.feasible
#check @BPSW.PoolPoint.price
#check @BPSW.PoolPoint.upper
#print axioms BPSW.PoolPoint.point
#print axioms BPSW.PoolPoint.feasible
#print axioms BPSW.PoolPoint.price
#print axioms BPSW.PoolPoint.upper
