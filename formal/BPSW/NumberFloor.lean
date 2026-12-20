import BPSW.NumberBase

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.NumberFloor

variable {x a s d m R : ℕ}

theorem div (ha : 0 < a) (hx : 2*a ≤ x) :
    (x:ℝ)/(2*a) ≤ (↑(x/a:ℕ):ℝ) ∧ (↑(x/a:ℕ):ℝ) ≤ (x:ℝ)/a := by
  have hh : x ≤ x / a * (2*a) := by
    have := Nat.mod_lt x ha
    have := Nat.div_add_mod x a
    have hf : 2 ≤ x/a := (Nat.le_div_iff_mul_le ha).mpr hx
    nlinarith
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  exact ⟨by exact_mod_cast hh,by exact_mod_cast Nat.div_mul_le_self x a⟩

theorem growth (p : Parameters s d) (c : ℝ) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, c * (bits s m:ℝ)^k ≤ W s m := by
  filter_upwards [SieveDyadic.dominates (c * (↑(24*s*s:ℕ):ℝ)^k) k,
    eventually_ge_atTop 1] with m he hm
  obtain ⟨_,_,hs,_⟩ := initial p hm
  rw [bits,Nat.cast_mul,mul_pow,← mul_assoc,W,Nat.cast_pow,Nat.cast_ofNat]
  exact he.trans (pow_le_pow_right₀ (by norm_num) hs)

theorem sizes (p : Parameters s d) (hr : 0 < R) :
    ∀ᶠ m : ℕ in atTop, 0 < N s R m ∧
      (X s m:ℝ) ≤ 2*(R:ℝ)*bits s m*N s R m ∧
      (N s R m:ℝ)*R*bits s m ≤ X s m := by
  filter_upwards [growth p (2*R) 1,eventually_ge_atTop 1] with m h hm
  obtain ⟨_,hl,_,hx⟩ := initial p hm
  rw [pow_one] at h
  have hu : 2*(R*bits s m) ≤ X s m := by
    rw [← mul_assoc]
    exact (by exact_mod_cast h : 2*R*bits s m ≤ W s m).trans hx
  have ha : 0 < R * bits s m := Nat.mul_pos hr (by omega)
  obtain ⟨h1,h2⟩ := div ha hu
  rw [div_le_iff₀ (by positivity),Nat.cast_mul] at h1
  rw [le_div_iff₀ (by positivity),Nat.cast_mul] at h2
  refine ⟨Nat.div_pos (by omega) ha,?_,?_⟩
  unfold N
  · linarith only [h1]
  · unfold N; linarith only [h2]

theorem price (p : Parameters s d) (hm : 0 < m) :
    1+Real.log (↑(X s m+1:ℕ):ℝ) ≤ 2*bits s m ∧
    PrimeCharge.fee (X s m+1) (W s m) ≤ P s*X s m/bits s m ∧
    1+(bits s m:ℝ)*(7056/Real.log (Z s d m)) ≤ G d := by
  obtain ⟨hw,hl,_,hx⟩ := initial p hm
  obtain ⟨_,_,hj,_⟩ := lengths p m
  have hh : (1:ℝ) ≤ X s m := by exact_mod_cast (show 1 ≤ X s m by omega)
  have he : (100:ℝ) ≤ bits s m := by exact_mod_cast hl
  have hb : (0:ℝ) < bits s m := by linarith
  have ht := Real.log_pos (by exact_mod_cast hw : (1:ℝ) < W s m)
  have hz := Real.log_pos (by exact_mod_cast (show 1 < Z s d m by
    have := (NumberBase.compare p hm).1
    nlinarith) : (1:ℝ) < Z s d m)
  have h2 := SieveDyadic.log_bounds
  have hlog : Real.log (X s m) = (bits s m:ℝ)*Real.log 2 := by
    rw [X,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  have hW : Real.log (X s m) = (8*(s:ℝ))*Real.log (W s m) := by
    rw [(powers s m).2.1,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hZ : Real.log (X s m) = (d:ℝ)*Real.log (Z s d m) := by
    rw [show X s m = Z s d m ^ d by rw [X,Z,← pow_mul,hj],Nat.cast_pow,Real.log_pow]
  have hx' : (↑(X s m+1:ℕ):ℝ) ≤ 2*X s m := by push_cast; linarith
  have hi : (bits s m:ℝ)/2 ≤ Real.log (X s m) := by
    rw [hlog]; linarith only [mul_le_mul_of_nonneg_left h2.1 hb.le]
  refine ⟨?_,?_,?_⟩
  · have hu := Real.log_le_log (by positivity) hx'
    rw [Real.log_mul (by norm_num) (by linarith)] at hu
    linarith only [hu,hlog,he,h2.2,mul_le_mul_of_nonneg_left h2.2 hb.le]
  · rw [PrimeCharge.fee,P,div_le_div_iff₀ ht hb]
    have hu := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (X s m))
    rw [hW] at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hx' hb.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (mul_nonneg (Nat.cast_nonneg (X s m)) ht.le)]
  rw [G,add_le_add_iff_left,← mul_div_assoc,div_le_iff₀ hz]
  rw [hZ] at hi
  linarith only [hi,hb]

end BPSW.NumberFloor

#check @BPSW.NumberFloor.div
#check @BPSW.NumberFloor.growth
#check @BPSW.NumberFloor.sizes
#check @BPSW.NumberFloor.price
#print axioms BPSW.NumberFloor.div
#print axioms BPSW.NumberFloor.growth
#print axioms BPSW.NumberFloor.sizes
#print axioms BPSW.NumberFloor.price
