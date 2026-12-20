import BPSW.ShortLogSum

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open Real BPSW.MasterCrt

namespace BPSW.ShortLogMoment

variable {S : Finset ℕ}

noncomputable def mass (S : Finset ℕ) := ∏ p ∈ S, (1 + 1/(p:ℝ))
noncomputable def cost (S : Finset ℕ) := ∑ p ∈ S, log p * (1/(p:ℝ))
noncomputable def value (U : Finset ℕ) := log (modulus U) * (1/(modulus U : ℝ))

theorem total (S : Finset ℕ) :
    mass S = ∑ U ∈ S.powerset, 1/(modulus U : ℝ) := by
  rw [mass,Finset.prod_one_add]
  exact Finset.sum_congr rfl fun U _ => by
    rw [Finset.prod_div_distrib,Finset.prod_const_one,modulus,Nat.cast_prod]

theorem pos (S : Finset ℕ) : 0 ≤ mass S := by
  unfold mass
  exact Finset.prod_nonneg fun _ _ => by positivity

private theorem next (hp : Primes S) {p : ℕ} (h : p ∉ S) (hpr : p.Prime) :
    (∑ U ∈ S.powerset, value (insert p U)) =
      (1 / (p:ℝ)) * (∑ U ∈ S.powerset, value U) + (log p * (1/(p:ℝ))) * mass S := by
  rw [total,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U hu => ?_
  have hi := Finset.mem_powerset.mp hu
  have hh : 0 < modulus U := Finset.prod_pos fun i h => (hp i (hi h)).pos
  have hE : modulus (insert p U) = p * modulus U :=
    Finset.prod_insert (fun h' => h (hi h'))
  rw [value,hE,Nat.cast_mul,Real.log_mul (by exact_mod_cast hpr.ne_zero)
    (by exact_mod_cast hh.ne'),value]
  ring

theorem moment (hp : Primes S) :
    (∑ U ∈ S.powerset, value U) ≤ cost S * mass S := by
  induction S using Finset.induction_on with
  | empty => simp [value,modulus,cost]
  | @insert p S h ih =>
    have hpr := hp p (Finset.mem_insert_self _ _)
    have hs : Primes S := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hc : cost (insert p S) = log p * (1/(p:ℝ)) + cost S := Finset.sum_insert h
    have hm : mass (insert p S) = (1 + 1/(p:ℝ))*mass S := Finset.prod_insert h
    rw [Finset.sum_powerset_insert h,next hs h hpr,hc,hm]
    have hn : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have ha := mul_le_mul_of_nonneg_left (ih hs) (by positivity : 0 ≤ 1/(p:ℝ))
    have hb := mul_nonneg (mul_nonneg hn (sq_nonneg (1/(p:ℝ)))) (pos S)
    linarith only [ih hs,ha,hb]

end BPSW.ShortLogMoment

#check @BPSW.ShortLogMoment.total
#check @BPSW.ShortLogMoment.pos
#check @BPSW.ShortLogMoment.moment
#print axioms BPSW.ShortLogMoment.total
#print axioms BPSW.ShortLogMoment.pos
#print axioms BPSW.ShortLogMoment.moment
