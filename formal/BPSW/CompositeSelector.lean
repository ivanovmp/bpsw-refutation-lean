import BPSW.Selfridge

namespace BPSW

/-- An odd composite other than 9 has an odd proper divisor at least 5. -/
theorem composite_has_odd_proper_divisor_ge_five {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (hneq : n ≠ 9) (hcomp : ¬ n.Prime) :
    ∃ m : ℕ, 5 ≤ m ∧ Odd m ∧ m ∣ n ∧ m < n := by
  obtain ⟨m, hmd, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hcomp
  obtain ⟨c, hmc⟩ := hmd
  have hoddmc : Odd (m * c) := by simpa only [← hmc] using hodd
  have hmOdd := (Nat.odd_mul.mp hoddmc).1
  have hcOdd := (Nat.odd_mul.mp hoddmc).2
  by_cases hm5 : 5 ≤ m
  · exact ⟨m, hm5, hmOdd, ⟨c, hmc⟩, hmn⟩
  · have hmrem := Nat.odd_iff.mp hmOdd
    have hm3 : m = 3 := by omega
    subst m
    have hcrem := Nat.odd_iff.mp hcOdd
    have hc5 : 5 ≤ c := by omega
    refine ⟨c, hc5, hcOdd, ?_, ?_⟩
    · rw [hmc]
      exact dvd_mul_left c 3
    · omega

/-- Composite nonsquares force a proper-gcd stopping candidate below index n. -/
theorem composite_selector_has_stop {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (hneq : n ≠ 9) (hcomp : ¬ n.Prime) :
    ∃ j : ℕ, j < n ∧ ¬ NoProperFactorAt n j := by
  obtain ⟨m, hm5, hmOdd, hmd, hmn⟩ :=
    composite_has_odd_proper_divisor_ge_five hn hodd hneq hcomp
  let j := (m - 5) / 2
  have hmrem := Nat.odd_iff.mp hmOdd
  have hmag : 2 * j + 5 = m := by dsimp [j]; omega
  have hjn : j < n := by omega
  have hg : (selfridgeD j).natAbs.gcd n = m := by
    rw [selfridgeD_natAbs, hmag, Nat.gcd_eq_left hmd]
  refine ⟨j, hjn, ?_⟩
  intro hno
  apply hno
  rw [hg]
  exact ⟨by omega, hmn⟩

#print axioms composite_selector_has_stop

end BPSW
