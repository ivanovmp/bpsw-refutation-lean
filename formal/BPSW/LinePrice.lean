import BPSW.NumberWindow

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.PrimeStage BPSW.CleanBand

namespace BPSW.LinePrice

variable {d D k K c s m R r n a p v f g τ h : ℕ}

theorem algebra (_hd : 1 ≤ d) (hD : 1 ≤ D) (hs : 1 ≤ s) (hR : 1 ≤ R)
    (hc : 100000000*d*D ≤ c) (hk : k = c*(s+1)) (hτ : 10000000*τ ≤ s+1)
    (hr : r = R*k) (hp : p = 10000*c*R)
    (hf : f = 6*(s+1)+2*(s+1)*(D+1)*(100*R)) :
    1000*d*f ≤ r ∧ 5000*r ≤ p*s ∧ 1000*(p*τ) ≤ r := by
  subst f p r k
  refine ⟨?_,?_,?_⟩
  · have hb : 6*(s+1)+2*(s+1)*(D+1)*(100*R) ≤ 406*R*D*(s+1) := by
      have hh : 1 ≤ R*D := Nat.mul_pos hR hD
      have he := Nat.mul_le_mul_left R hD
      nlinarith only [Nat.mul_le_mul_right (s+1) hh,Nat.mul_le_mul_right (s+1) he]
    have ht := Nat.mul_le_mul_left (1000*d) hb
    have hu := Nat.mul_le_mul_right (R*(s+1)) hc
    linarith only [ht,hu,Nat.zero_le (d*R*D*(s+1))]
  · linarith only [Nat.mul_le_mul_left (R*c) hs]
  · linarith only [Nat.mul_le_mul_left (R*c) hτ]

theorem fees (hd : 1 ≤ d) (hn : 1 ≤ n) (hk : n ≤ k) (ha : n ≤ 4*d*a)
    (hv : v ≤ k) (hs : s ≤ k) (hp : p ≤ k)
    (hr : 10000*d*(K+k) ≤ r) (hf : 1000*d*f ≤ r) (ht : 5000*r ≤ p*s)
    (hh : h = r/(4*n)) :
    f+v+12*r+2*K+2*s+2*k+2 ≤ p*s ∧
    f+K+2*k+2 ≤ a*(h+1) ∧ f+v+p+v+2*k+2 ≤ a*(h+1) ∧
    100*n ≤ 2*a*(h+1) := by
  have hw : r < (h+1)*(4*n) := by
    rw [hh]
    have := Nat.mod_lt r (show 0 < 4*n by omega)
    have := Nat.div_add_mod r (4*n)
    nlinarith
  have he : r < 16*d*(a*(h+1)) := by
    linarith only [hw,Nat.mul_le_mul_right (h+1) ha]
  have hi : f+K+7*k ≤ a*(h+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000*d by positivity)
    linarith only [hr,hf,he,Nat.zero_le (d*K),Nat.zero_le (d*k),Nat.zero_le r]
  have hu : 100*n ≤ 2*a*(h+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
    linarith only [hr,he,Nat.mul_le_mul_left d hk,Nat.zero_le (d*K),Nat.zero_le (d*k)]
  have hh' : 10000*(K+k) ≤ r := by
    linarith only [hr,Nat.mul_le_mul_right (K+k) hd]
  have hf' : 1000*f ≤ r := by linarith only [hf,Nat.mul_le_mul_right f hd]
  omega

theorem top (hr : 0 < R) (hm : k < 50*(m+1)) :
    (2:ℕ)^(2*(R*k)) < (2^(100*R))^(m+1) := by
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by linarith only [Nat.mul_lt_mul_of_pos_left hm hr])

end BPSW.LinePrice

#check @BPSW.LinePrice.algebra
#check @BPSW.LinePrice.fees
#check @BPSW.LinePrice.top
#print axioms BPSW.LinePrice.algebra
#print axioms BPSW.LinePrice.fees
#print axioms BPSW.LinePrice.top
