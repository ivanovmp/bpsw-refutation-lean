import BPSW.SieveTypeOne
import BPSW.SieveTypeTwo

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical ArithmeticFunction ArithmeticFunction.zeta
open ArithmeticFunction BPSW.SieveVaughan BPSW.SieveBilinear BPSW.SievePrimitive
open BPSW.SieveConvolution
open BPSW.SieveBands (packets)

namespace BPSW.SieveMangoldt

variable {a b k U Y₀ Y F D : ℕ} {except : Packet → Prop} {i : Packet}

private theorem split_raw (i : Packet) (hu : U ≤ a) (b : ℕ) :
    raw Λ a b i = raw (shortMu U * log) a b i - raw (shortMix U * ζ) a b i +
      raw (longMu U * longLambda U) a b i := by
  unfold raw
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : lo U Λ n = 0 := if_neg (not_le.mpr (hu.trans_lt (Finset.mem_Ioc.mp hn).1))
  unfold weight coeff
  rw [identity U, ArithmeticFunction.add_apply, show ∀ x y : AF, (x-y) n = x n - y n from fun _ _ => rfl, ArithmeticFunction.add_apply, h, add_zero]
  push_cast
  ring

noncomputable def fee (U Y₀ Y F : ℕ) : ℝ :=
  (U:ℝ) * (1 * (1+Real.log Y) * (2*F) / Y₀) +
    ((U^2 : ℕ) : ℝ) * ((1+Real.log Y) * 1 * (2*F) / Y₀)

private theorem row (hi : i ∈ packets D F except) (hU : 0 < U)
    (hu : U^2 ≤ Y₀) (h0 : Y₀ ≤ a) (hab : a ≤ b) (hb : b ≤ Y) :
    ‖raw Λ a b i‖ ≤ fee U Y₀ Y F + ‖raw (longMu U * longLambda U) a b i‖ := by
  have h1 : U ≤ U^2 := le_self_pow₀ hU (by decide)
  have hp := hU.trans_le (h1.trans hu)
  have hy := h0.trans (hab.trans hb)
  have hY := hp.trans_le hy
  have hz (n : ℕ) (hn : 0 < n) : (ζ : AF) n = 1 := by
    rw [natCoe_apply,zeta_apply_ne hn.ne', Nat.cast_one]
  rw [split_raw i (h1.trans (hu.trans h0))]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
  unfold fee
  refine add_le_add (SieveTypeOne.single hi (fun n _ _ => shortMu_bound U n)
    (fun _ hn => shortMu_zero hn) ?_ ?_ ?_ hp h0 hb (h1.trans (hu.trans hy)))
    (SieveTypeOne.single hi ?_ (fun _ hn => shortMix_zero hn) ?_ ?_ zero_le_one
      hp h0 hb (hu.trans hy))
  · intro n hn hny
    exact ⟨Real.log_nonneg (by exact_mod_cast hn),SieveTypeTwo.upper hn hny⟩
  · intro u v h hv _
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hv)
  · exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hY))
  · intro n hn hnu
    exact (shortMix_bound U n).trans (SieveTypeTwo.upper hn (hnu.trans (hu.trans hy)))
  · intro n hn _
    rw [hz n hn]
    exact ⟨zero_le_one,le_rfl⟩
  · intro u v h hv _
    rw [hz u h,hz v (h.trans_le hv)]

noncomputable def cost (k U Y₀ Y F : ℕ) :=
  (F:ℝ)^2 * fee U Y₀ Y F + SieveTypeTwo.cost k U Y F

theorem bound (D F : ℕ) (except : Packet → Prop) (hU : 0 < U)
    (hu : U^2 ≤ Y₀) (h0 : Y₀ ≤ a) (hab : a ≤ b) (hb : b ≤ Y) (hk : Y ≤ 2^k) :
    (∑ i ∈ packets D F except, ‖raw Λ a b i‖) ≤ cost k U Y₀ Y F := by
  have hY := (show 0 < U^2 by positivity).trans_le (hu.trans (h0.trans (hab.trans hb)))
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast hY)
  refine (Finset.sum_le_sum (fun i hi => row hi hU hu h0 hab hb)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast SieveSmall.count F D except)
    (by unfold fee; positivity)) (SieveTypeTwo.bound hU hY hk D F except hab hb)

end BPSW.SieveMangoldt

#check @BPSW.SieveMangoldt.bound
#print axioms BPSW.SieveMangoldt.bound
