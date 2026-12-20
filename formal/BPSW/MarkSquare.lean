import BPSW.MarkResidue
import BPSW.PrimeInterval

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.MarkSquare

theorem bound {p v A B : ℕ} (hp : p.Prime) (hv : ¬ p ∣ v) (hab : A ≤ B) (hB : p^2 ≤ B) :
    (∑ u ∈ Finset.Ioc A B, if u*v ≡ 1 [MOD p^2] then (1:ℝ) else 0) ≤
      2*(B:ℝ)/(p:ℝ)^2 := by
  have hd : 0 < p^2 := pow_pos hp.pos _
  have hc : v.Coprime (p^2) := hp.coprime_pow_of_not_dvd hv
  obtain ⟨r, hr⟩ := MarkResidue.inverse_class hd hc
  have hCount := (abs_le.mp (PrimeInterval.count r hab hd)).2
  have hp2 : (0:ℝ) < (p:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hp.pos) _
  have hB' : (p:ℝ)^2 ≤ B := by exact_mod_cast hB
  have hunit : (1:ℝ) ≤ (B:ℝ)/(p:ℝ)^2 :=
    (le_div_iff₀ hp2).mpr (by simpa only [one_mul] using hB')
  have hlen : ((B:ℝ)-A)/(p:ℝ)^2 ≤ (B:ℝ)/(p:ℝ)^2 :=
    div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hp2.le
  calc
    _ = (↑((Finset.Ioc A B).filter (fun u => u ≡ r [MOD p^2])).card:ℝ) := by
      simp only [hr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((B:ℝ)-A)/(p:ℝ)^2 + 1 := by
      rw [Nat.cast_pow] at hCount
      linarith only [hCount]
    _ ≤ (B:ℝ)/(p:ℝ)^2 + (B:ℝ)/(p:ℝ)^2 := add_le_add hlen hunit
    _ = _ := by ring

end BPSW.MarkSquare

#check @BPSW.MarkSquare.bound
#print axioms BPSW.MarkSquare.bound
