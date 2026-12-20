import BPSW.GramAssembly
import BPSW.MinorRowsClosure

set_option Elab.async false
set_option exponentiation.threshold 20000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramFinish


open MinorCase MinorMidpoint MinorNetwork MinorOrbit GramAssembly

theorem constant (d : Data) : (4:ℝ)^8000*2^15 ≤ (d.b:ℝ)^7 := by
  have h := d.hg
  unfold BandGrid.g at h
  have hl : 16015 ≤ Nat.log 2 d.b := by omega
  have hb : 1 ≤ d.b := le_trans (by decide) d.hb
  have hp : 2^16015 ≤ d.b :=
    (Nat.pow_le_pow_right (by decide) hl).trans (Nat.pow_log_le_self _ (by omega))
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
  exact_mod_cast hp.trans (Nat.le_self_pow (by decide : 7 ≠ 0) d.b)

theorem cancel {X Y C F G : ℝ} (hx : 0 < X) (hy : 0 < Y) (hf : 0 ≤ F) (hg : 0 ≤ G)
    (hc : C * 2^15 ≤ X^7) :
    C*(2^15*Y^2/X^63)*(1/Y*F)*(1/Y*G)*X^56 ≤ F*G := by
  calc
    _ = (C*2^15/X^7)*(F*G) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hf hg) ((div_le_one (pow_pos hx _)).mpr hc)

theorem gram (d : Data) : MinorTwoForms.Gram d := by
  intro t ht f g hf hg
  have hn (u : MinorActualDegree.Family d) : 0 ≤ size (graph d t) u :=
    Finset.sum_nonneg fun _ _ => MinorDifference.squared _
  have hb : 0 < (d.b:ℝ) := by
    exact_mod_cast (show 0 < d.b from (by decide : 0 < 2^28).trans_le d.hb)
  exact (mul_le_mul_of_nonneg_right (clean_bound ht hf hg) (pow_nonneg hb.le 56)).trans
    (cancel hb (by positivity : 0 < (↑(2^d.y:ℕ):ℝ)) (hn f) (hn g) (constant d))

end BPSW.GramFinish

#check @BPSW.GramFinish.constant
#check @BPSW.GramFinish.cancel
#check @BPSW.GramFinish.gram
#print axioms BPSW.GramFinish.constant
#print axioms BPSW.GramFinish.cancel
#print axioms BPSW.GramFinish.gram
