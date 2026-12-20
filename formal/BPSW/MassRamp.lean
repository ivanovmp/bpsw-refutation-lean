import BPSW.MassReady

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.MassData

namespace BPSW.MassRamp


noncomputable def cut (p R : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 ((R*x - (↑(4*p+1:ℕ):ℝ))/2))

noncomputable def ramp (p R i q : ℕ) := cut p R (Real.log q / Real.log i)

theorem range (p R i q : ℕ) : 0 ≤ ramp p R i q ∧ ramp p R i q ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

variable {i q R p s m r u a b : ℕ}

theorem zero (hi : 1 < i) (hq : 1 ≤ q) (hl : 2^a ≤ i) (hu : q ≤ 2^b)
    (h : R*b ≤ (4*p+1)*a) : ramp p R i q = 0 := by
  have hh : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi)
  have he := Real.log_le_log (by positivity : 0 < (↑(2^a:ℕ):ℝ)) (Nat.cast_le.mpr hl)
  have hf := Real.log_le_log (by exact_mod_cast (show 0 < q from hq) : 0 < (q:ℝ))
    (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he hf
  have hh' : R * (Real.log q / Real.log i) ≤ (↑(4*p+1:ℕ):ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hh]
    have h' : (R:ℝ)*b ≤ (↑(4*p+1:ℕ):ℝ)*a := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (4*p+1)),
      mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) R)]
  rw [ramp,cut,max_eq_left (by linarith only [hh']),min_eq_right zero_le_one]

theorem one (hi : 1 < i) (hl : i ≤ 2^a) (hu : 2^b ≤ q)
    (h : (4*p+3)*a ≤ R*b) : ramp p R i q = 1 := by
  have hh : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi)
  have he := Real.log_le_log (by positivity : 0 < (↑(2^b:ℕ):ℝ)) (Nat.cast_le.mpr hu)
  have hf := Real.log_le_log (by exact_mod_cast (show 0 < i by omega) : 0 < (i:ℝ))
    (Nat.cast_le.mpr hl)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he hf
  have hh' : (↑(4*p+3:ℕ):ℝ) ≤ R * (Real.log q / Real.log i) := by
    rw [← mul_div_assoc,le_div_iff₀ hh]
    have h' : (↑(4*p+3:ℕ):ℝ)*a ≤ (R:ℝ)*b := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) (4*p+3))]
  rw [ramp,cut,min_eq_left]
  apply le_max_of_le_right
  push_cast at hh' ⊢
  linarith only [hh']

def denom (s r p : ℕ) := 4*K s*step r p

theorem both (hs : 100 ≤ s) (hp : 1 ≤ p) (hu : 4*p+3 ≤ u)
    (hu' : u = m/step r p) (hi : i ∈ Finset.Ioc (N s m) (2*N s m))
    (he : X s m = 2*N s m) :
    (∀ q : ℕ, 1 ≤ q → q ≤ lo p u → ramp p (denom s r p) i q = 0) ∧
    (∀ q : ℕ, MassData.hi p u ≤ q → ramp p (denom s r p) i q = 1) := by
  have hw : 0 < step r p := by unfold step; positivity
  have hK : 1 ≤ K s := by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hl : step r p*u ≤ m := by rw [hu']; exact Nat.mul_div_le _ _
  have hh : m < step r p*(u+1) := by
    rw [mul_comm]; apply (Nat.div_lt_iff_lt_mul hw).mp; omega
  obtain ⟨hl',hh'⟩ := MassGrid.ramp hK hw hu hl hh
  obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
  rw [← he] at h2
  have hi' : 1 < i := lt_of_le_of_lt (by unfold N; exact Nat.pow_pos (by decide)) h1
  refine ⟨fun q hq h => zero hi' hq h1.le h hl',fun q hq => ?_⟩
  rw [MassData.hi,lo,← pow_add] at hq
  exact one hi' h2 hq hh'

end BPSW.MassRamp

#check @BPSW.MassRamp.range
#check @BPSW.MassRamp.zero
#check @BPSW.MassRamp.one
#check @BPSW.MassRamp.both
#print axioms BPSW.MassRamp.range
#print axioms BPSW.MassRamp.zero
#print axioms BPSW.MassRamp.one
#print axioms BPSW.MassRamp.both
