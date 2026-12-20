import BPSW.MomentMass
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentClass


open BPSW.MomentGrid BPSW.MomentMass
variable {k r s P Z W t : ℕ}

theorem split_F (hz : Z = P*W) (a l : ℤ) (x : Grid k r) :
    F Z a l x = ∑ c : Fin P, F W (a+l*c.val) (l*P) x := by
  rw [mul_comm] at hz
  subst Z
  unfold F
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun n _ => ?_
  change char x (p k (a + l * (↑(c.val+P*n.val):ℤ))) = _
  push_cast
  ring_nf

theorem jensen (hp : 0 < P) (y : Fin P → ℝ) (hy : ∀ i, 0 ≤ y i) (n : ℕ) :
    (P:ℝ) * (∑ i, y i)^n ≤ (P:ℝ)^n * ∑ i, y i ^ n := by
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  have he : (∑ _i : Fin P, (P:ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hp'.ne']
  have h := (convexOn_pow n).map_sum_le (p:=y)
    (fun _ _ => inv_nonneg.mpr hp'.le) he (fun i _ => hy i)
  simp only [smul_eq_mul,inv_mul_eq_div,← Finset.sum_div,div_pow] at h
  rw [div_le_div_iff₀ (by positivity) hp'] at h
  simpa only [mul_comm] using h

theorem transfer (hp : 0 < P) (hz : Z = P*W) (hs : 1 ≤ s) (a l : ℤ) (x : Grid k r)
    (hh : (Z:ℝ)/2^t ≤ ‖F Z a l x‖) :
    (P:ℝ) * ‖F Z a l x‖^(2*s) ≤ (2:ℝ)^(2*s)*P^(2*s) *
      ∑ c : Fin P, if (W:ℝ) / 2^(t+1) ≤ ‖F W (a+l*c.val) (l*P) x‖ then
        ‖F W (a+l*c.val) (l*P) x‖^(2*s) else 0 := by
  let f (c : Fin P) := F W (a+l*c.val) (l*P) x
  let z := (W:ℝ)/2^(t+1)
  let y (c : Fin P) := if z ≤ ‖f c‖ then ‖f c‖ else 0
  have hy (i) : 0 ≤ y i := by unfold y; split <;> positivity
  have h1 : ‖F Z a l x‖ ≤ (∑ i, y i) + (P:ℝ)*z := by
    rw [split_F hz]
    refine (norm_sum_le _ _).trans ?_
    have ht : ∀ i, ‖f i‖ ≤ y i + z := by
      intro i
      unfold y
      split
      · exact le_add_of_nonneg_right (by unfold z; positivity)
      · rename_i h
        rw [zero_add]
        exact le_of_not_ge h
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
  have he : (Z:ℝ)/2^t = 2 * P * z := by
    rw [hz,Nat.cast_mul]
    unfold z
    rw [pow_succ]
    ring
  have h2 : ‖F Z a l x‖ ≤ 2 * ∑ i, y i := by linarith
  calc
    _ ≤ (P:ℝ) * (2 * ∑ i, y i)^(2*s) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity)
    _ = (2:ℝ)^(2*s) * (P * (∑ i, y i)^(2*s)) := by rw [mul_pow]; ring
    _ ≤ (2:ℝ)^(2*s) * (P^(2*s) * ∑ i, y i^(2*s)) :=
      mul_le_mul_of_nonneg_left (jensen hp y hy _) (by positivity)
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold y f z
      split
      · rfl
      · exact zero_pow (by omega)

end BPSW.MomentClass

#check @BPSW.MomentClass.split_F
#check @BPSW.MomentClass.jensen
#check @BPSW.MomentClass.transfer
#print axioms BPSW.MomentClass.split_F
#print axioms BPSW.MomentClass.jensen
#print axioms BPSW.MomentClass.transfer
