import BPSW.PrimeInterval
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PairClass


theorem bound {a d J : ℕ} (hd : 0 < d) (hj : d ≤ J) :
    (∑ l ∈ Finset.Icc 1 J, if d ∣ 1+a*l then (1:ℝ) else 0) ≤ 2*J*(d:ℝ)⁻¹ := by
  by_cases hx : ∃ t, d ∣ 1+a*t
  swap
  · rw [Finset.sum_eq_zero fun l _ => if_neg (fun h => hx ⟨l,h⟩)]
    positivity
  obtain ⟨t,ht⟩ := hx
  have hc : d.Coprime a := by
    have hg : d.gcd a ∣ 1+a*t := (Nat.gcd_dvd_left d a).trans ht
    have hg' := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d a) t
    exact Nat.dvd_one.mp ((Nat.dvd_add_left hg').mp hg)
  have he (l : ℕ) (hl : d ∣ 1+a*l) : l ≡ t [MOD d] := by
    have h1 := (Nat.modEq_zero_iff_dvd.mpr hl).trans (Nat.modEq_zero_iff_dvd.mpr ht).symm
    exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' 1 h1)
  have hcount := (abs_le.mp (PrimeInterval.count t (Nat.zero_le J) hd)).2
  have h1 : (1:ℝ) ≤ (J:ℝ)/d := (le_div_iff₀ (by positivity)).mpr
    (by simpa using (Nat.cast_le.mpr hj : (d:ℝ) ≤ J))
  have hs : (Finset.Icc 1 J).filter (fun l => d ∣ 1+a*l) ⊆
      (Finset.Ioc 0 J).filter (fun l => l ≡ t [MOD d]) := by
    intro l hl
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (Finset.mem_Icc.mp h),he l h'⟩
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
  rw [Nat.cast_zero,sub_zero] at hcount
  rw [div_eq_mul_inv] at h1 hcount
  linarith only [h1,hcount]

end BPSW.PairClass

#check @BPSW.PairClass.bound
#print axioms BPSW.PairClass.bound
