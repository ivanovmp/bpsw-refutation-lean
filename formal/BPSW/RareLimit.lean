import BPSW.SieveDyadic

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.RareLimit


open Filter

theorem eventual (C k : ℕ) :
    ∀ᶠ b : ℕ in atTop, (C*(Nat.log 2 b+1))^k ≤ b := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (SieveDyadic.dominates ((2*(C:ℝ))^k) k)
  filter_upwards [eventually_ge_atTop (2^(l+1))] with b hb
  let L := Nat.log 2 b
  have hp : l+1 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) hb
  have hn : (2*C)^k * L^k ≤ 2^L := by exact_mod_cast hl L (by omega)
  have h0 : 0 < b := (by positivity : 0 < (2:ℕ)^(l+1)).trans_le hb
  refine le_trans ?_ (hn.trans (Nat.pow_log_le_self _ h0.ne'))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by change C*(L+1) ≤ _; nlinarith) k

theorem size {b d D E A V : ℕ} (hd : 0 < d) (hb : (D*d)^20 ≤ b)
    (he : E^20 ≤ b^19) (ha : A ≤ 2^E) (hv : 2^(b/d) ≤ V) : A^D ≤ V := by
  have hh : (D*d*E)^20 ≤ b^20 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul hb he).trans_eq (by ring)
  have hh' : D*d*E ≤ b := le_of_not_gt fun h =>
    (not_lt_of_ge hh) (Nat.pow_lt_pow_left h (by decide))
  have hi : E*D ≤ b/d :=
    (Nat.le_div_iff_mul_le hd).mpr ((by ring : E*D*d = D*d*E).trans_le hh')
  refine (Nat.pow_le_pow_left ha D).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) hi).trans hv

end BPSW.RareLimit

#check @BPSW.RareLimit.eventual
#check @BPSW.RareLimit.size
#print axioms BPSW.RareLimit.eventual
#print axioms BPSW.RareLimit.size
