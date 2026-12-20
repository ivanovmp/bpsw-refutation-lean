import BPSW.NumberBase

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.NumberRisk

variable {D k t : ℕ}

def divisor (D k : ℕ) := 100*D*k
def degree (D k t : ℕ) := t/divisor D k
def amp (D : ℕ) := 10000*D^2

theorem bounds (hd : 0 < D) (hk : 0 < k) (ht : 16 ≤ t) :
    (↑(degree D k t):ℝ)+1 ≤ (t:ℝ)/8 ∧
    (t:ℝ) ≤ ((degree D k t:ℝ)+1)*(100*D*k:ℝ) := by
  have hp : 100 ≤ divisor D k :=
    (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ hk)
  have hlo : degree D k t * 100 ≤ t := (Nat.mul_le_mul_left _ hp).trans
    (Nat.div_mul_le_self t _)
  have hhi : t ≤ (degree D k t+1)*divisor D k := by
    have := Nat.mod_lt t (by omega : 0 < divisor D k)
    have := Nat.div_add_mod t (divisor D k)
    unfold degree
    nlinarith
  rw [le_div_iff₀ (by norm_num)]
  exact ⟨by exact_mod_cast (show (degree D k t+1)*8 ≤ t by omega),
    by unfold divisor at hhi; exact_mod_cast hhi⟩

private theorem algebra {a h T H D b : ℝ} (ha : 0 < a) (ht : 0 ≤ T) (hd : 0 ≤ D)
    (hs : 10*(D+1)*a ≤ D*T) (hh : 10*H*h^4 ≤ a) (hb : 100*D*T ≤ b*a) :
    10*((D+1)*T + T^2*(D/a + D*(h^2/a)^2*H)) ≤ T/8*b := by
  have h1 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ T*a)
  have h2 := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ D*T^2)
  have h3 := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ T*a)
  field_simp
  linarith only [h1,h2,h3,mul_nonneg (mul_nonneg hd ha.le) (sq_nonneg T)]

theorem risk {h H : ℝ} (hd : 0 < D) (hk : 0 < k) (ht : 16 ≤ t)
    (hs : 10*(D+1)*(amp D*k) ≤ t) (hh : 10*H*h^4 ≤ (↑(amp D*k:ℕ):ℝ)) :
    10*PoolRates.charge (amp D*k:ℕ) h t H D ≤
      ((t:ℝ)/8)*((degree D k t:ℝ)+1) := by
  refine algebra (by unfold amp; positivity) (by positivity) (by positivity) ?_ hh ?_
  · exact_mod_cast hs.trans (Nat.le_mul_of_pos_left _ hd)
  have he := mul_le_mul_of_nonneg_left (bounds hd hk ht).2
    (by positivity : 0 ≤ 100*(D:ℝ))
  unfold amp
  push_cast
  linarith only [he]

theorem pair {C : ℝ} {M : ℕ} (hm : 200*(2*C+2*D+1)*(amp D:ℝ)^2 ≤ M) (k : ℕ) :
    100*((2*C+2*D+1)*(↑(amp D*k:ℕ):ℝ)^2) ≤ Real.log (↑(2^(M*k^2):ℕ):ℝ) := by
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have hl := mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1
    (by positivity : 0 ≤ (M:ℝ)*k^2)
  linarith only [hl,mul_le_mul_of_nonneg_right hm (sq_nonneg (k:ℝ))]

end BPSW.NumberRisk

#check @BPSW.NumberRisk.bounds
#check @BPSW.NumberRisk.risk
#check @BPSW.NumberRisk.pair
#print axioms BPSW.NumberRisk.bounds
#print axioms BPSW.NumberRisk.risk
#print axioms BPSW.NumberRisk.pair
