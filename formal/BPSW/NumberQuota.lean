import BPSW.NumberLoss
import BPSW.NumberUnits

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.HitTorsion BPSW.PrimeStage

namespace BPSW.NumberQuota

variable {v p u r h l K D g i t k c A x m B τ w : ℕ}

theorem split (hs : 2*v+2*l+K+2 ≤ i*t/2) (ha : 2*K ≤ A*t)
    (hl : 5+2*p+D ≤ k) (hm : 2*u ≤ k)
    (hlo : 3*l+K+g+4*k ≤ i*t) (ht : 2*v^7+1 ≤ t)
    (hi : 5 ≤ i) (hh : 6*h ≤ r) (hd : 2*(p+D+K) ≤ r)
    (hr : i*t+2*v^7+1 ≤ 3*r) (hb : v^8 = 64*4410000*r) :
    2*v+2*l+(i/A+1)*K+2 ≤ i*t ∧
    1+p+(D+3*h+K)+(bits v-4*r) ≤ v^8-i*t ∧
    6+2*p+bits v+(D+3*l+K+g)+5*u ≤ v^8-i*t+i*(4*t) := by
  have he : 2*(i/A*K) ≤ i*t := by
    calc
      _ = i/A*(2*K) := by ring
      _ ≤ i/A*(A*t) := Nat.mul_le_mul_left _ ha
      _ ≤ i*t := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  rw [add_mul _ 1,one_mul,bits,show i*(4*t)=4*(i*t) by ring]
  have hi' : t ≤ i*t := Nat.le_mul_of_pos_left _ (by omega)
  omega

variable {X T Z U P H W j n : ℕ}

theorem build (z : Scalars X T Z U P H W) (C : Control z.V)
    (hx : X ≤ 2^n) (hn : n ≤ v^8)
    (hD : D = 3+n*CutoffPaid.count z) (hp : 4*D ≤ v) (hv : v^30 ≤ 2^v)
    (hk : z.K ≤ v^9) (hz : v^30 ≤ Z) (hj : n*z.K ≤ bits v*j)
    (hb : v^8 = 64*4410000*r) (hw : w+1 ≤ 2^r)
    (hB : 4*B+2 ≤ r) (hc : ∀ j, C.cap j ≤ 2^g*j^τ)
    (hi : 5 ≤ i) (hpi : i < p) (hzu : z.s = 2*u+1)
    (hu : B+τ+4*t ≤ u) (hTop : 10+p+6*bits v+5*z.s ≤ p*z.s)
    (hs : 2*v+2*l+z.K+2 ≤ i*t/2) (ha : 2*z.K ≤ A*t)
    (hl : 5+2*p+D ≤ k) (hm : 2*u ≤ k)
    (hlo : 3*l+z.K+g+4*k ≤ i*t) (ht : 2*v^7+1 ≤ t)
    (hh : 6*h ≤ r) (hd : 2*(p+D+z.K) ≤ r)
    (hr : i*t+2*v^7+1 ≤ 3*r) :
    CleanNeeds.Bounds z v j (2^(64*r)) (2^l)
      (2^(v^8-i*t)+2^(v^8-i*t)) (2^(i/A+1)) ∧
    SieveMixBuild.price C (CleanNeeds.ceiling z) z.K (2^l) (2^h) (2^i) (2^p) z.s
      (SieveDyadic.hi v) B (2^(64*r)) w ≤ (↑(2^(v^8-i*t):ℕ):ℝ) := by
  obtain ⟨h1,h2,h3⟩ := split hs ha hl hm hlo ht hi hh hd hr hb
  subst D
  have hh' : 4*B ≤ 2^r := (show 4*B ≤ r by omega).trans (Nat.lt_two_pow_self (n := r)).le
  exact ⟨NumberUnits.bounds z hx hn hp hv hk hz hj (by omega) hb h1 hr,
    NumberLoss.price C (NumberUnits.ceiling z hx) hc hi hpi hzu hu (by omega)
      (by unfold bits; omega) hw hB hh' hTop h2 h3⟩

end BPSW.NumberQuota

#check @BPSW.NumberQuota.split
#check @BPSW.NumberQuota.build
#print axioms BPSW.NumberQuota.split
#print axioms BPSW.NumberQuota.build
