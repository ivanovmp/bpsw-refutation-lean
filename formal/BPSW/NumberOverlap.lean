import BPSW.NumberOuter

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor

namespace BPSW.NumberOverlap

variable {s d r m R : ℕ}

noncomputable def factor (d R : ℕ) : ℝ := 64*(1+8*R*(2:ℝ)^width d)
noncomputable def payment (s d R m : ℕ) : ℝ := factor d R * (2*(bits s m:ℝ))^2

theorem product (p : Good s d r) (hr : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      16*(↑(W s m^r:ℕ):ℝ)*((W s m:ℝ)*(↑(W s m^2:ℕ):ℝ)*cap s r m) ≤ N s R m := by
  filter_upwards [sizes p.toParameters hr,growth p.toParameters (32*R) 1,
    eventually_ge_atTop 1] with m hh hw hm
  have he := (gap p hm).2.2.2.1
  have hx : (↑(W s m^r:ℕ):ℝ)*((W s m:ℝ)*(↑(W s m^2:ℕ):ℝ)*cap s r m)*W s m =
      X s m := by exact_mod_cast he
  rw [pow_one] at hw
  have hu := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) (N s R m))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr
    (show 0 < W s m by have := (initial p.toParameters hm).1; omega) : (0:ℝ) < W s m)
  linarith only [hx,hh.2.1,hu]

private theorem join {w b H t U z h R n c : ℝ}
    (ht : 1 ≤ t) (hw : 0 ≤ w*b*H) (hp : 16*t*(w*b*H) ≤ n)
    (hu : U ≤ 2*z) (hU : 0 ≤ U) (hz : z ≤ 2*R*(h/2)*n)
    (hh : 1 ≤ h) (hl : 1 + Real.log c ≤ h) (hc : w/c ≤ 1) (hn : 0 ≤ n) (D : ℕ) :
    w*b*H + (2:ℝ)^D * U * (1 + Real.log c + w/c) ≤
      (64*(1+8*R*(2:ℝ)^D)*h^2/64)*n := by
  have hb : w*b*H ≤ h^2*n := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ hh (n := 2)) hn
    nlinarith only [hp, hw, mul_le_mul_of_nonneg_right ht hw, this]
  have hx : U*(1+Real.log c+w/c) ≤ 8*R*h^2*n := by
    have he : 0 ≤ R*h*n := by linarith only [hu,hU,hz]
    have hi : U ≤ 4*R*h*n := by linarith only [hu,hz,he]
    have h1 := mul_le_mul_of_nonneg_left (show 1+Real.log c+w/c ≤ 2*h by linarith) hU
    linarith only [h1,mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ 2*h)]
  linarith only [hb,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)^D)]

theorem overlap (p : Good s d r) (hr : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      (W s m:ℝ)*(↑(W s m^2:ℕ):ℝ)*cap s r m +
        (2:ℝ)^width d * (↑(X s m+1:ℕ):ℝ) *
          (1+Real.log (T s m)+(W s m:ℝ)/T s m) ≤
      (payment s d R m/64)*N s R m := by
  filter_upwards [product p hr,sizes p.toParameters hr,eventually_ge_atTop 1] with m hp hh hm
  obtain ⟨hw,hb,_,hx⟩ := initial p.toParameters hm
  have ht : W s m ≤ T s m := by
    rw [(powers s m).2.2]; exact Nat.le_self_pow (by decide) _
  have hs : 1 ≤ s := by have := p.wide; have := p.big; omega
  have hc : T s m ≤ X s m := by
    rw [(powers s m).2.1,(powers s m).2.2]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have he : (0:ℝ) < T s m := by exact_mod_cast (show 0 < T s m by omega)
  refine join (z := X s m) (R := R) (h := 2*bits s m) (t := ↑(W s m^r:ℕ))
    (by exact_mod_cast Nat.one_le_pow r (W s m) (by omega))
    (by positivity) hp (by exact_mod_cast (show X s m+1 ≤ 2*X s m by omega))
    (by positivity) ?_ ?_ ?_ ?_ (by positivity) (width d)
  · linarith only [hh.2.1]
  · exact_mod_cast (show 1 ≤ 2*bits s m by omega)
  · apply le_trans _ (price p.toParameters hm).1
    exact add_le_add le_rfl (Real.log_le_log he (by exact_mod_cast (hc.trans (Nat.le_succ _))))
  · exact (div_le_one he).2 (by exact_mod_cast ht)

end BPSW.NumberOverlap

#check @BPSW.NumberOverlap.product
#check @BPSW.NumberOverlap.overlap
#print axioms BPSW.NumberOverlap.product
#print axioms BPSW.NumberOverlap.overlap
