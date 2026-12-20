import BPSW.CleanNeeds

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveBridge BPSW.PrimeStage

namespace BPSW.NumberUnits

variable {X T Z A B H W v j d K l c u n r : ℕ}

theorem ceiling (x : Scalars X T Z A B H W) (hx : X ≤ 2^n) :
    CleanNeeds.ceiling x ≤ 2^(3+n*CutoffPaid.count x) := by
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hx _)

theorem space (hd : d^4 ≤ cut v) (hv : v^30 ≤ 2^v) :
    units d (2^l) (2^c) K v ≤ 2^(2*v+2*l+c*K) := by
  have hd' : d^2 ≤ 2^v := by
    rcases Nat.eq_zero_or_pos d with he | he
    · simp [he]
    exact (Nat.pow_le_pow_right he (by decide : 2 ≤ 4)).trans hd
  refine (Nat.mul_le_mul (Nat.mul_le_mul hd' (le_refl (index (2^l) (2^c) K))) hv).trans ?_
  rw [index,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by linarith)

theorem bounds (x : Scalars X T Z A B H W) (hx : X ≤ 2^n) (hn : n ≤ v^8)
    (ht : 4*(3+n*CutoffPaid.count x) ≤ v) (hv : v^30 ≤ 2^v)
    (hk : x.K ≤ v^9) (hz : v^30 ≤ Z) (hj : n*x.K ≤ bits v*j)
    (hr : 0 < r) (hb : v^8 = 64*4410000*r)
    (hs : 2*v+2*l+c*x.K+2 ≤ u) (hu : u+2*v^7+1 ≤ 3*r) :
    CleanNeeds.Bounds x v j (2^(64*r)) (2^l) (2^(v^8-u)+2^(v^8-u)) (2^c) := by
  have hd : (CleanNeeds.ceiling x)^4 ≤ cut v := by
    refine (Nat.pow_le_pow_left (ceiling x hx) 4).trans ?_
    rw [← pow_mul,cut,mul_comm _ 4]
    exact Nat.pow_le_pow_right (by decide) ht
  have he := space (l := l) (c := c) (K := x.K) hd hv
  refine ⟨one_lt_pow₀ (by decide) (by positivity),?_,hd,hx.trans
    (Nat.pow_le_pow_right (by decide) hn),hk,hz,?_,by positivity,by positivity,?_,?_⟩
  · rw [← pow_mul,radix]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (Nat.pow_le_pow_left hx _).trans ?_
    rw [hi,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hj
  · refine (Nat.mul_le_mul_left _ he).trans ?_
    rw [← two_mul,← mul_assoc,show (2:ℕ)*2 = 2^2 by decide,← pow_add,← pow_add,lo]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (Nat.mul_le_mul_left _ he).trans ?_
    rw [show (8:ℕ) = 2^3 by decide,hi,lo,← pow_add,← pow_add,← pow_add,bits]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end BPSW.NumberUnits

#check @BPSW.NumberUnits.ceiling
#check @BPSW.NumberUnits.space
#check @BPSW.NumberUnits.bounds
#print axioms BPSW.NumberUnits.ceiling
#print axioms BPSW.NumberUnits.space
#print axioms BPSW.NumberUnits.bounds
