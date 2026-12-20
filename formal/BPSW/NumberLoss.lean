import BPSW.NumberCost
import BPSW.NumberPairs

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.HitTorsion BPSW.NumberCost

namespace BPSW.NumberLoss

variable {d V K l h p g B u τ i s y a r w x D : ℕ}

private theorem half {P Q z : ℕ} (hP : 1+p+P+z ≤ x)
    (hQ : 6+2*p+y+Q+5*u ≤ x+i*a) :
    (↑(2^p:ℕ):ℝ)*2^P*2^z +
      32*(↑(2^p:ℕ):ℝ)^2*(↑(2^y:ℕ):ℝ)*2^Q*32^u/(↑(2^i:ℕ):ℝ)^a ≤ (↑(2^x:ℕ):ℝ) := by
  push_cast
  have ha : (2:ℝ)*(2^p*2^P*2^z) ≤ 2^x := by
    rw [← pow_add,← pow_add,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : (2:ℝ)*(32*(2^p)^2*2^y*2^Q*32^u/(2^i)^a) ≤ 2^x := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),show (32:ℝ) = 2^5 by norm_num,
      ← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,
      ← pow_add,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [ha,hb]

theorem price (C : Control V)
    (hd : d ≤ 2^D) (hc : ∀ j, C.cap j ≤ 2^g*j^τ)
    (hi : 5 ≤ i) (hp : i < p) (hs : s = 2*u+1) (hu : B+τ+a ≤ u)
    (hr : 1 ≤ r) (hy : 64*r ≤ y) (hw : w+1 ≤ 2^r) (hb : 4*B+2 ≤ r)
    (hb' : 4*B ≤ 2^r) (ht : 10+p+6*y+5*s ≤ p*s)
    (hH : 1+p+(D+3*h+K)+(y-4*r) ≤ x)
    (hL : 6+2*p+y+(D+3*l+K+g)+5*u ≤ x+i*a) :
    SieveMixBuild.price C d K (2^l) (2^h) (2^i) (2^p) s (2^y) B (2^(64*r)) w ≤
      (↑(2^x:ℕ):ℝ) := by
  refine le_trans ?_ (half hH hL)
  refine NumberMix.bound C ((show 32 = (2:ℕ)^5 by decide).le.trans
    (Nat.pow_le_pow_right (by decide) hi)) (Nat.pow_lt_pow_right (by decide) hp)
    hs hu (by positivity) (by positivity) (by positivity)
    (NumberPairs.bound hr hy hw hb hb') (top ht) (fun j _ => high C hd j)
    (fun _ _ hj => low C hd hc hj)

end BPSW.NumberLoss

#check @BPSW.NumberLoss.price
#print axioms BPSW.NumberLoss.price
