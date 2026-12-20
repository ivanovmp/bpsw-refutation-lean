import BPSW.PrimeUpper

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.PrimeSift

namespace BPSW.PrimeBand

variable {Z Y m : ℕ} {S : Finset ℕ}

theorem segment (a : ℕ) (hz : 1 < Z) (hm : 0 < m) (hmz : m^2 ≤ Z) (hy : Z ≤ Y)
    (hs : ∀ r ∈ S, r.Prime ∧ Y < r ∧ r ≤ 2*Y ∧ Nat.ModEq m r a) :
    (∑ r ∈ S, 1/(r:ℝ)) ≤ 3528 / ((m.totient:ℝ)*Real.log Z) := by
  have hp := Nat.totient_pos.mpr hm
  have hy' : 0 < Y := by omega
  have hsub : S ⊆ primes Y (2*Y) m a := by
    intro r hr
    obtain ⟨hl,hh,hu,he⟩ := hs r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hh,hu⟩,he⟩,hl⟩
  have hL : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz)
  have he : scale Y (2*Y) m = (Y:ℝ)/m := by
    unfold scale
    push_cast
    ring
  have hl : Real.log Z ≤ 2 * Real.log (scale Y (2*Y) m) := by
    rw [he,Real.log_div (by positivity) (by positivity)]
    have hh := Real.log_le_log (by positivity : 0 < (m:ℝ)^2) (by exact_mod_cast hmz : (m:ℝ)^2 ≤ Z)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith only [hh,Real.log_le_log (by positivity : 0 < (Z:ℝ)) (by exact_mod_cast hy : (Z:ℝ) ≤ Y)]
  have hn : 1 < scale Y (2*Y) m := by
    rw [he,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show m < Y by nlinarith)
  have hc := PrimeUpper.bound a (by omega : Y ≤ 2*Y) hm hn.le
  push_cast at hc
  have hh : (S.card:ℝ) * m.totient * Real.log Z ≤ 3528 * Y := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)) hL.le) ?_
    have h := mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ ((primes Y (2*Y) m a).card:ℝ) * m.totient)
    linarith only [h,hc]
  calc
    _ ≤ ∑ _r ∈ S, 1/(Y:ℝ) := Finset.sum_le_sum fun r hr =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hs r hr).2.1.le)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
        div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc]
      exact hh

theorem upper (a : ℕ) (hz : 1 < Z) (hm : 0 < m) (hmz : m^2 ≤ Z) (j : ℕ)
    (hs : ∀ r ∈ S, r.Prime ∧ Z < r ∧ r ≤ Z*2^j ∧ Nat.ModEq m r a) :
    (∑ r ∈ S, 1/(r:ℝ)) ≤ j * (3528 / ((m.totient:ℝ)*Real.log Z)) := by
  induction j generalizing S with
  | zero =>
    have he : S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr => ?_
      obtain ⟨_,hl,hu,_⟩ := hs r hr
      simp only [pow_zero,mul_one] at hu
      omega
    simp [he]
  | succ j ih =>
    have hy : Z ≤ Z*2^j := Nat.le_mul_of_pos_right _ (by positivity)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun r => r ≤ Z*2^j),Nat.cast_succ,
      add_mul,one_mul]
    refine add_le_add (ih ?_) (segment a hz hm hmz hy ?_)
    · intro r hr
      obtain ⟨hh,h⟩ := Finset.mem_filter.mp hr
      obtain ⟨hp,hl,_,he⟩ := hs r hh
      exact ⟨hp,hl,h,he⟩
    · intro r hr
      obtain ⟨hh,h⟩ := Finset.mem_filter.mp hr
      obtain ⟨hp,_,hu,he⟩ := hs r hh
      rw [pow_succ,← mul_assoc,mul_comm _ 2] at hu
      exact ⟨hp,lt_of_not_ge h,hu,he⟩

end BPSW.PrimeBand

#check @BPSW.PrimeBand.segment
#check @BPSW.PrimeBand.upper
#print axioms BPSW.PrimeBand.segment
#print axioms BPSW.PrimeBand.upper
