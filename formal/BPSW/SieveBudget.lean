import BPSW.SieveSmallPrice
import BPSW.SieveMeanPrice
import BPSW.SieveGeometric

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 650000
open BPSW.SieveMean BPSW.SieveBands

namespace BPSW.SieveBudget

variable {W T D Z k b Y₀ Y N J : ℕ} {a r A δ : ℝ}

structure Shape (b Y₀ Y k W J : ℕ) (A r a : ℝ) : Prop where
  start : b^10000 ≤ Y₀
  order : Y₀ ≤ Y
  width : Y ≤ b*Y₀
  top : W^4 ≤ b
  first : 3 ≤ b
  last : J.factorial ≤ b
  bands : 200*J ≤ b
  bits : (k:ℝ)+1 ≤ A
  height : 1+Real.log Y ≤ A
  square : A^2 ≤ b
  pos : 0 ≤ a
  size : a ≤ r
  product : a*(11*A^6) ≤ r
  enough : 600 ≤ r
  decay : r^32 ≤ W

theorem bound (s : Shape b Y₀ Y k W J A r a) (ht : W ≤ T) (hu : T ≤ W^4) (hd : D^2 ≤ T)
    (hz : Z ≤ b) (hN : N ≤ (b^100)^(2*J)) (hδ : δ ≤ 1/(W:ℝ)^15) :
    ∃ c : Cover Y (b^100) N,
      SieveSmall.cap D T (δ + error k Y₀ Y) (cost k (b^1000) Y₀ Y (b^100)) a +
        high c D Z Y₀ (1+Real.log Y) (1/(b:ℝ)^2) ≤ 1/100 := by
  have hb := s.first
  have hb' : 1 ≤ b := by omega
  have h0 := s.start
  have hy : 0 < Y₀ := lt_of_lt_of_le (by positivity) h0
  have hl : 1 ≤ 1+Real.log Y := le_add_of_nonneg_right
    (Real.log_nonneg (by exact_mod_cast hy.trans_le s.order))
  have ha := hl.trans s.height
  have hd' := ((show D ≤ D^2 by nlinarith).trans hd).trans (hu.trans s.top)
  have he : 1+Real.log Y ≤ b := s.height.trans ((le_self_pow₀ ha
    (by decide : (2:ℕ) ≠ 0)).trans s.square)
  have hF : (b^100)^6 ≤ Y := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hb' (by decide : 100*6 ≤ 10000)).trans (h0.trans s.order)
  obtain ⟨c,hc⟩ := SieveGeometric.bound hb hy (by linarith : 0 ≤ 1+Real.log Y) he
    s.width hd' hz s.last hF hN
  have hJ : (J:ℝ)/b ≤ 1/200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast s.bands
  have hr : 600 ≤ r := s.enough
  have hr' : 1 ≤ r := by linarith
  have hw : (1:ℝ) ≤ W := (one_le_pow₀ hr').trans s.decay
  have hh : (W:ℝ)^15 ≤ (b:ℝ)^201 := by
    have hh : W ≤ b := (show W ≤ W^4 by
      exact le_self_pow₀ (by exact_mod_cast hw) (by decide)).trans s.top
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hh) _).trans
      (pow_le_pow_right₀ (by exact_mod_cast hb') (by decide))
  have herr := (SieveMeanPrice.prime_error hb' h0 s.width s.bits hl s.height s.square).trans
    (one_div_le_one_div_of_le (by positivity) hh)
  have hsum : δ + error k Y₀ Y ≤ 2/(W:ℝ)^15 :=
    (add_le_add hδ herr).trans_eq (by ring)
  have hm := (mul_le_mul_of_nonneg_left (SieveMeanPrice.bound hb' h0 s.width
    s.bits hl s.height s.square) s.pos).trans s.product
  have hs := SieveSmallPrice.bound hr' s.decay ht hu hd s.pos s.size hsum hm
  have hs' : 3/r ≤ 1/200 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨c,(add_le_add (hs.trans hs') (hc.trans hJ)).trans (by norm_num)⟩

end BPSW.SieveBudget

#check @BPSW.SieveBudget.bound
#print axioms BPSW.SieveBudget.bound
