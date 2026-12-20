import BPSW.ShortLogMoment
import Mathlib.NumberTheory.Harmonic.Bounds

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.ShortLogMoment

namespace BPSW.ShortTruncate

variable {S : Finset ℕ}

theorem small (hp : Primes S) (N : ℕ) :
    (∑ U ∈ S.powerset, if modulus U ≤ N then 1/(modulus U : ℝ) else 0) ≤
      1 + log N := by
  let V := S.powerset.filter fun U => modulus U ≤ N
  have he (U) (h : U ∈ V) : (modulus U).primeFactors = U :=
    Nat.primeFactors_prod fun _ hi => hp _ (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1 hi)
  have hi : Set.InjOn modulus ↑V := by
    intro U hu W hw h
    exact (he U hu).symm.trans ((congrArg Nat.primeFactors h).trans (he W hw))
  have hs : V.image modulus ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hh,hN⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_Icc.mpr ⟨Finset.prod_pos fun i h => (hp i (Finset.mem_powerset.mp hh h)).pos,hN⟩
  have hh := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  rw [← Finset.sum_filter]
  refine le_trans ?_ hh
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (i:ℝ)⁻¹)
    hs (fun i _ _ => by positivity)
  rw [Finset.sum_image hi] at hu
  simpa only [one_div] using hu

theorem mertens {z : ℕ} (hz : 1 < z) (hp : Primes S) (hs : ∀ i ∈ S, i ≤ z) :
    mass S ≤ 2 * (1 + 48 * log z) := by
  let L := 48 * log z
  have ht : 0 < L := mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hz))
  have hl : log (↑(z^48 : ℕ) : ℝ) = L := by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num [L]
  have hi : L * mass S ≤ L * (1+L) + (∑ U ∈ S.powerset, value U) := by
    have hh := small hp (z^48)
    rw [hl] at hh
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hh ht.le) le_rfl)
    rw [total,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun U hu => ?_
    have hpos : 0 < modulus U :=
      Finset.prod_pos fun i h => (hp i (Finset.mem_powerset.mp hu h)).pos
    split
    · exact le_add_of_nonneg_right (mul_nonneg (Real.log_nonneg
        (by exact_mod_cast hpos : (1:ℝ) ≤ modulus U)) (by positivity))
    · next hn =>
      rw [mul_zero,zero_add]
      have hR : 0 < (↑(z^48 : ℕ) : ℝ) := by
        have : 0 < z := by omega
        positivity
      have hh' := Real.log_le_log hR (Nat.cast_le.mpr (le_of_not_ge hn))
      rw [hl] at hh'
      exact mul_le_mul_of_nonneg_right hh' (by positivity)
  have hc : cost S ≤ 24 * log z := ShortLogSum.bound z hz.le S hp hs
  have hm := (moment hp).trans (mul_le_mul_of_nonneg_right hc (ShortLogMoment.pos S))
  apply le_of_mul_le_mul_left _ ht
  unfold L at *
  linarith only [hi,hm]

end BPSW.ShortTruncate

#check @BPSW.ShortTruncate.small
#check @BPSW.ShortTruncate.mertens
#print axioms BPSW.ShortTruncate.small
#print axioms BPSW.ShortTruncate.mertens
