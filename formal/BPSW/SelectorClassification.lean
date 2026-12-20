import BPSW.Acceptances
import BPSW.CompositeSelector
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
Restrictions on the actual first Selfridge discriminant. Quadratic
reciprocity includes the sign of each candidate; replacing a negative
candidate by its magnitude before reciprocity would be incorrect.
-/

namespace BPSW

theorem selfridge_jacobi_reciprocity {n : ℕ} (ho : Odd n) (k : ℕ) :
    jacobiSym (selfridgeD k) n = jacobiSym (n : ℤ) (2 * k + 5) := by
  rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hk : k = 2 * a := by omega
    rw [hk, selfridgeD_even]
    have hcast : (4 * (a : ℤ) + 5) = ((4 * a + 5 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    have heq : 2 * (2 * a) + 5 = 4 * a + 5 := by omega
    rw [heq]
    exact jacobiSym.quadratic_reciprocity_one_mod_four (by omega) ho
  · have hk : k = 2 * a + 1 := by omega
    rw [hk, selfridgeD_odd]
    have hcast : (4 * (a : ℤ) + 7) = ((4 * a + 7 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, jacobiSym.neg _ ho]
    have heq : 2 * (2 * a + 1) + 5 = 4 * a + 7 := by omega
    rw [heq]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four' ⟨2 * a + 3, by omega⟩ h1
    · rw [ZMod.χ₄_nat_three_mod_four h3,
        jacobiSym.quadratic_reciprocity_three_mod_four (by omega) h3]
      ring

theorem selectedCore_earlier_prime_character_ne_neg_one {n k p : ℕ}
    (ho : Odd n) (hsel : SelectedCore n k) (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) (hpk : p < 2 * k + 5) : jacobiSym (n : ℤ) p ≠ -1 := by
  have hodd := hp.odd_of_ne_two (by omega)
  have hmod := Nat.odd_iff.mp hodd
  have hmag : 2 * ((p - 5) / 2) + 5 = p := by omega
  have hindex : (p - 5) / 2 < k := by omega
  have hh := hsel.2 _ hindex
  rwa [selfridge_jacobi_reciprocity ho, hmag] at hh

/-- The coprimality at five rules out a hidden zero at the first candidate.
No coprimality for the rest of the prefix is assumed in this core theorem. -/
theorem selectedCore_prime_magnitude_or_minus15 {n k : ℕ}
    (ho : Odd n) (h5 : Nat.Coprime 5 n) (hsel : SelectedCore n k) :
    Nat.Prime (2 * k + 5) ∨ k = 5 := by
  have hJ : jacobiSym (n : ℤ) (2 * k + 5) = -1 := by
    rw [← selfridge_jacobi_reciprocity ho]
    exact hsel.1
  obtain ⟨p, hp, hpd, hpJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have hpbound : p ≤ 2 * k + 5 := Nat.le_of_dvd (by omega) hpd
  by_cases heq : p = 2 * k + 5
  · exact Or.inl (heq ▸ hp)
  have hplt : p < 2 * k + 5 := by omega
  have hpodd : Odd p := (show Odd (2 * k + 5) from ⟨k + 2, by omega⟩).of_dvd_nat hpd
  have hp3 : p = 3 := by
    have hppos := hp.two_le
    have hrem := Nat.odd_iff.mp hpodd
    by_contra hh
    have hp5 : 5 ≤ p := by omega
    exact selectedCore_earlier_prime_character_ne_neg_one ho hsel hp hp5 hplt hpJ
  subst p
  by_cases hk : k ≤ 5
  · have hk2 : k ≠ 2 := fun hh => selectedCore_not_nine n (hh ▸ hsel)
    have hdiv : 3 ∣ 2 * k + 5 := hpd
    right
    omega
  have hkpos : 0 < k := by omega
  have hfive_not := hsel.2 0 hkpos
  rw [selfridge_jacobi_reciprocity ho] at hfive_not
  norm_num only [mul_zero, zero_add] at hfive_not
  have hfive : jacobiSym (n : ℤ) 5 = 1 := by
    have hg : (n : ℤ).gcd 5 = 1 := by
      exact h5.symm
    exact (jacobiSym.eq_one_or_neg_one hg).resolve_right hfive_not
  have h15 : jacobiSym (n : ℤ) 15 = -1 := by
    rw [show 15 = 3 * 5 by decide, jacobiSym.mul_right, hpJ, hfive]
    norm_num
  have hnot := hsel.2 5 (by omega)
  rw [selfridge_jacobi_reciprocity ho] at hnot
  norm_num only [mul_add, Nat.reduceMul, Nat.reduceAdd] at hnot
  exact False.elim (hnot h15)

theorem selected_prime_magnitude_or_minus15 {n k : ℕ}
    (hn : 3 ≤ n) (ho : Odd n) (hsel : Selected n k) :
    Nat.Prime (2 * k + 5) ∨ k = 5 := by
  by_cases h5 : 5 ∣ n
  · have hn5 : n ≤ 5 := by
      by_contra hh
      exact no_selected_of_five_dvd h5 (by omega) k hsel
    have h5n : 5 ≤ n := Nat.le_of_dvd (by omega) h5
    have hneq : n = 5 := by omega
    subst n
    have hfirst : SelectedCore 5 1 := by
      constructor
      · norm_num [selfridgeD]
      · intro j hj
        have heq : j = 0 := by omega
        subst j
        norm_num [selfridgeD]
    have hk : k = 1 := selectedCore_unique hsel.1 hfirst
    left
    rw [hk]
    decide
  · exact selectedCore_prime_magnitude_or_minus15 ho
      (Nat.prime_five.coprime_iff_not_dvd.mpr h5) hsel.1

theorem guarded_discriminant_prime_or_minus15 {n k : ℕ} (hg : InputGuards n k) :
    Nat.Prime (selfridgeD k).natAbs ∨ selfridgeD k = -15 := by
  rcases selected_prime_magnitude_or_minus15 hg.1 hg.2.1 hg.2.2.2.1 with hp | hk
  · exact Or.inl (by rwa [selfridgeD_natAbs])
  · right
    rw [hk]
    norm_num [selfridgeD]

theorem selected_prefix_coprime_of_abs_lt {n k : ℕ}
    (hsel : Selected n k) (hbound : (selfridgeD k).natAbs < n) :
    ∀ j ≤ k, (selfridgeD j).natAbs.Coprime n := by
  intro j hj
  have hjbound : (selfridgeD j).natAbs < n := by
    rw [selfridgeD_natAbs] at hbound ⊢
    omega
  have hpos : 0 < (selfridgeD j).natAbs := by rw [selfridgeD_natAbs]; omega
  have hgpos : 0 < (selfridgeD j).natAbs.gcd n := Nat.gcd_pos_of_pos_left n hpos
  have hglt : (selfridgeD j).natAbs.gcd n < n :=
    (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)).trans_lt hjbound
  have hsafe := hsel.2 j hj
  change (selfridgeD j).natAbs.gcd n = 1
  by_contra hh
  exact hsafe ⟨by omega, hglt⟩

theorem guarded_composite_discriminant_abs_lt {n k : ℕ}
    (hg : InputGuards n k) (hcomp : ¬ Nat.Prime n) : (selfridgeD k).natAbs < n := by
  have hn9 : n ≠ 9 := by simpa using hg.2.2.1 3
  obtain ⟨m, hm5, hmOdd, hmd, hmn⟩ :=
    composite_has_odd_proper_divisor_ge_five hg.1 hg.2.1 hn9 hcomp
  have hmod := Nat.odd_iff.mp hmOdd
  have hmag : 2 * ((m - 5) / 2) + 5 = m := by omega
  have hh := selected_abs_lt_of_proper_divisor hg.2.2.2.1
    (j := (m - 5) / 2) (by simpa only [hmag] using hmd) (by simpa only [hmag] using hmn)
  rw [hmag] at hh
  exact hh.trans hmn

theorem guarded_composite_prefix_coprime {n k : ℕ}
    (hg : InputGuards n k) (hcomp : ¬ Nat.Prime n) :
    ∀ j ≤ k, (selfridgeD j).natAbs.Coprime n :=
  selected_prefix_coprime_of_abs_lt hg.2.2.2.1
    (guarded_composite_discriminant_abs_lt hg hcomp)

theorem guarded_composite_earlier_prime_character_one {n k p : ℕ}
    (hg : InputGuards n k) (hcomp : ¬ Nat.Prime n)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hplt : p < 2 * k + 5) :
    jacobiSym (n : ℤ) p = 1 := by
  have hpo := hp.odd_of_ne_two (by omega)
  have hmod := Nat.odd_iff.mp hpo
  have hmag : 2 * ((p - 5) / 2) + 5 = p := by omega
  have hjlt : (p - 5) / 2 < k := by omega
  have hc := guarded_composite_prefix_coprime hg hcomp ((p - 5) / 2) hjlt.le
  have hcInt : (selfridgeD ((p - 5) / 2)).gcd n = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hc
  have hJ := (jacobiSym.eq_one_or_neg_one hcInt).resolve_right
    (hg.2.2.2.1.1.2 _ hjlt)
  rwa [selfridge_jacobi_reciprocity hg.2.1, hmag] at hJ

theorem guarded_composite_character_three_of_large_index {n k : ℕ}
    (hg : InputGuards n k) (hcomp : ¬ Nat.Prime n) (hk : 5 < k) :
    jacobiSym (n : ℤ) 3 = 1 := by
  have hc := guarded_composite_prefix_coprime hg hcomp 5 hk.le
  have hcInt : (selfridgeD 5).gcd n = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hc
  have h15 := (jacobiSym.eq_one_or_neg_one hcInt).resolve_right
    (hg.2.2.2.1.1.2 5 hk)
  rw [selfridge_jacobi_reciprocity hg.2.1] at h15
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at h15
  have h5 := guarded_composite_earlier_prime_character_one hg hcomp Nat.prime_five
    (by omega) (by omega)
  rw [show 15 = 3 * 5 by decide, jacobiSym.mul_right, h5, mul_one] at h15
  exact h15

#print axioms selfridge_jacobi_reciprocity
#print axioms selectedCore_prime_magnitude_or_minus15
#print axioms selected_prime_magnitude_or_minus15
#print axioms guarded_discriminant_prime_or_minus15
#print axioms guarded_composite_prefix_coprime
#print axioms guarded_composite_earlier_prime_character_one
#print axioms guarded_composite_character_three_of_large_index

end BPSW
