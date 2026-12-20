import BPSW.LinePrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.PrimeStage BPSW.CleanBand

namespace BPSW.LineSlice

variable {X T Z A B H W n w v y p a h k b r R : ℕ}

theorem place (hx : X ≤ 2^n) (hn : 3 ≤ n) (ha : 2*a ≤ n) (hZ : Z = 2^(2*a))
    (hh : h = r/(4*n)) (hy : 100*n ≤ 2*a*(h+1))
    (ht : 2^(1000*p) ≤ X) (hq : 0 < p) (hw : w+r+n ≤ 2^p) :
    300 ≤ 2*a*(h+1) ∧ X^100 ≤ 2^(2*a*(h+1)) ∧
    (3*(w+2*a*(h+1))+1)^200 ≤ X ∧ Z^(h+1) = 2^(2*a*(h+1)) := by
  have he : h*(4*n) ≤ r := by rw [hh]; exact Nat.div_mul_le_self _ _
  have hf : 2*a*(h+1) ≤ r+n := by
    linarith only [he,Nat.mul_le_mul_right (h+1) ha,Nat.zero_le r]
  have hp : 2 ≤ 2^p := Nat.le_self_pow (by omega) _
  have hu : 3*(w+2*a*(h+1))+1 ≤ (2^p)^3 := by
    have := Nat.pow_le_pow_left hp 2
    rw [pow_succ _ 2]
    nlinarith
  refine ⟨by omega,(Nat.pow_le_pow_left hx 100).trans ?_,
    (Nat.pow_le_pow_left hu 200).trans (le_trans ?_ ht),by rw [hZ,← pow_mul]⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def slice (d : Scalars X T Z A B H W)
    (n a h w P p k R : ℕ)
    (hx : X ≤ 2^n) (hn : 3 ≤ n) (ha : 2*a ≤ n) (hZ : Z = 2^(2*a))
    (hh : h = R*k/(4*n)) (hy : 100*n ≤ 2*a*(h+1))
    (ht : 2^(1000*P) ≤ X) (hq : 0 < P) (hw : w+R*k+n ≤ 2^P)
    (hr : 0 < R) (hm : k < 50*(d.m+1)) (hp : p ≤ P) (hmax : 2^P ≤ d.qmax)
    (hj : 2*n*d.K ≤ w) : Slice d := by
  have he := place hx hn ha hZ hh hy ht hq hw
  have hh' : 2 ≤ X := (Nat.le_self_pow (by omega : 1000*P ≠ 0) _).trans ht
  have hw' : 2^(1000*p) ≤ X :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 1000 hp)).trans ht
  have hl := NumberWindow.range hw' he.1 (by omega) he.2.1
  refine ⟨2^(R*k),2^(2*(R*k)),2^(100*R),2^p,h,h,w,
    (↑(2^(2*a*(h+1)):ℕ):ℝ),by positivity,by exact_mod_cast LinePrice.top hr hm,
    by positivity,(Nat.pow_le_pow_right (by decide) hp).trans hmax,hl.1,
    by rw [he.2.2.2],hl.2.1,hl.2.2,NumberWindow.cover hh' he.2.2.1,?_⟩
  have h1 : X^(d.K+d.K) ≤ 2^w*2^(2*a*(h+1)) := by
    refine (Nat.pow_le_pow_left hx _).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [hj,Nat.zero_le (2*a*(h+1))])
  exact_mod_cast h1

end BPSW.LineSlice

#check @BPSW.LineSlice.place
#check @BPSW.LineSlice.slice
#print axioms BPSW.LineSlice.place
#print axioms BPSW.LineSlice.slice
