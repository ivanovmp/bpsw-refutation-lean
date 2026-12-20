import BPSW.StairTriangle

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotReplace BPSW.ShiftTriangle

namespace BPSW.MarkDominate


open BPSW.StairGrid BPSW.StairError BPSW.StairTriangle BPSW.StairPartition BPSW.MarginCut

variable {N H Q b k q : ℕ} {F G M : ℕ → ℕ → ℝ}

theorem band (hH : 0 < H) (hd : Q ∣ H) (hm : ∀ u v, |F u v - G u v| ≤ M u v) :
    |rectangles N H Q F - rectangles N H Q G| ≤ ∑ u ∈ Finset.Ioc H (2*H), full N M u := by
  rw [rectangles,rectangles,bands hd,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← Finset.sum_sub_distrib]
  obtain ⟨hl,_,_,_⟩ := limits hH hd (Finset.mem_range.mp hj)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  obtain ⟨hu',hu''⟩ := Finset.mem_Ioc.mp hu
  rw [piece,piece,full,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ => hm u v).trans ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc
    (Nat.div_le_div_left hu'.le (hH.trans_le hl)) (Nat.div_le_div_left hu'' ((hH.trans_le hl).trans hu')))
      (fun v _ _ => (abs_nonneg _).trans (hm u v))

theorem bound {A D B : Weight} (hN : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k)
    (hm : ∀ u v, |F u v - G u v| ≤ term A D B u v) :
    |stair N b k (2^q) F - stair N b k (2^q) G| ≤
      tri N A (fun u => if u ∈ lost b k then 0 else D u) (fun _ => B) := by
  rw [stair,stair,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ)),
    expand A D B hN hk,← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => ?_)) (by positivity)
  have he := (StairBand.bounds hk hi).2.1
  have hqi := hq.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he)
  rw [pow_succ']
  exact band (by positivity) (pow_dvd_pow 2 hqi) hm

end BPSW.MarkDominate

#check @BPSW.MarkDominate.band
#check @BPSW.MarkDominate.bound
#print axioms BPSW.MarkDominate.band
#print axioms BPSW.MarkDominate.bound
