import BPSW.GramKernel
import BPSW.GramLow

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramRow


open BPSW.SignalPhase BPSW.GramRight BPSW.ArcGrid BPSW.GramKernel

variable {b P V m : ℕ} {E : Finset ℤ}

theorem price (hb : 32 ≤ b) (hp : 2 ≤ P) (hm : 2*m ≤ 2^(2*b)) :
    2 + 12*(P:ℝ)*(1+Real.log (2*m+1:ℕ)) ≤ (P:ℝ)*(b:ℝ)^2 := by
  have hn : 2*m+1 ≤ 2^(2*b+1) := by
    have := (by positivity : 0 < (2:ℕ)^(2*b))
    rw [pow_succ]
    omega
  have hh := Real.log_le_log (by positivity : (0:ℝ) < ↑(2*m+1:ℕ))
    (Nat.cast_le (α := ℝ) |>.mpr hn)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at h2
  have hc := hh.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)
  push_cast at hc
  have hbr : (32:ℝ) ≤ b := by exact_mod_cast hb
  have hpr : (2:ℝ) ≤ P := by exact_mod_cast hp
  have he : 1+12*(1+Real.log (2*m+1:ℕ)) ≤ (b:ℝ)^2 := by push_cast; nlinarith
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg P),hpr]

theorem row (hb : 32 ≤ b) (hp : 2 ≤ P) (hm : 2*m ≤ 2^(2*b))
    (hE : E ⊆ freq m)
    (hbig : ∀ u : ℕ, V ≤ u^3 → u ≤ 2*m →
      ‖∑ v ∈ Finset.Ioc V (2*V), rot P V (u:ℤ) v‖ ≤ (V:ℝ)/E.card)
    (k : ℤ) (hk : k ∈ E) :
    (∑ l ∈ E, ‖mat P V k l‖) ≤ (V:ℝ)*P*(b:ℝ)^2 := by
  have hc : 0 < (E.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k,hk⟩)
  have he (l : ℤ) (hl : l ∈ E) : ‖mat P V k l‖ ≤
      ((if l = k then (V:ℝ) else 0) + V/(E.card:ℝ)) +
        ((V:ℝ)*6*P)*(1/((k-l).natAbs:ℝ)) := by
    rw [kernel]
    by_cases hn : l = k
    · subst l
      refine (norm_sum_le _ _).trans ?_
      have hs : (Finset.Ioc V (2*V)).card = V := by rw [Nat.card_Ioc]; omega
      simp only [norm_rot,Finset.sum_const,nsmul_eq_mul,hs,mul_one,if_true]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    rw [if_neg hn,zero_add]
    rcases lt_or_ge ((k-l).natAbs^3) V with h | h
    · refine (GramLow.bound (by omega : 0 < (k-l).natAbs) hp h).trans ?_
      exact (le_of_eq (by ring : (V:ℝ)*(6*(P:ℝ)/((k-l).natAbs:ℝ)) = (V:ℝ)*6*P*(1/((k-l).natAbs:ℝ)))).trans
        (le_add_of_nonneg_left (by positivity))
    · have h₁ := Finset.mem_Icc.mp (hE hk)
      have h₂ := Finset.mem_Icc.mp (hE hl)
      exact (hbig _ h (by omega)).trans (le_add_of_nonneg_right (by positivity))
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq' E k,if_pos hk,
    Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne',← Finset.mul_sum]
  have hw := mul_le_mul_of_nonneg_left (harmonic hE k hk) (by positivity : 0 ≤ (V:ℝ)*6*P)
  linarith only [hw,mul_le_mul_of_nonneg_left (price hb hp hm) (Nat.cast_nonneg V)]

end BPSW.GramRow

#check @BPSW.GramRow.price
#check @BPSW.GramRow.row
#print axioms BPSW.GramRow.price
#print axioms BPSW.GramRow.row
