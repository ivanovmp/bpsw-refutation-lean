import BPSW.Acceptances
import ProofBranch.FermatLifting

namespace BPSW

theorem weak_primePower_lift {n p E : ℕ} (h : AcceptsWW n) (hne : n ≠ 2)
    (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n) :
    (2 : ZMod (p ^ E)) ^ (p - 1) = 1 := by
  have hn3 := guardedAccepts_three_le_of_ne_two h hne
  exact ProofBranch.fermat2_primePower_lift (by omega) hp hE hdiv
    (acceptsWW_fermat2_of_ne_two h hne)

theorem weak_not_dvd_nine {n : ℕ} (h : AcceptsWW n) : ¬ 9 ∣ n := by
  by_cases hn2 : n = 2
  · subst n
    decide
  · have hn3 := guardedAccepts_three_le_of_ne_two h hn2
    exact ProofBranch.fermat2_not_dvd_nine (by omega)
      (acceptsWW_fermat2_of_ne_two h hn2)

theorem weak_not_dvd_fortynine {n : ℕ} (h : AcceptsWW n) : ¬ 49 ∣ n := by
  by_cases hn2 : n = 2
  · subst n
    decide
  · have hn3 := guardedAccepts_three_le_of_ne_two h hn2
    exact ProofBranch.fermat2_not_dvd_fortynine (by omega)
      (acceptsWW_fermat2_of_ne_two h hn2)

theorem strong_not_dvd_nine {n : ℕ} (h : AcceptsSS n) : ¬ 9 ∣ n :=
  weak_not_dvd_nine (acceptsSS_implies_WW h)

theorem strong_not_dvd_fortynine {n : ℕ} (h : AcceptsSS n) : ¬ 49 ∣ n :=
  weak_not_dvd_fortynine (acceptsSS_implies_WW h)

/-- Any Fermat/ordinary-Lucas counterexample has neither 9 nor 49 as a divisor. -/
theorem weak_counterexample_restrictions {n : ℕ} (h : AcceptsWW n) :
    ¬ 9 ∣ n ∧ ¬ 49 ∣ n ∧ (5 ∣ n → n ≤ 5) := by
  refine ⟨weak_not_dvd_nine h, weak_not_dvd_fortynine h, ?_⟩
  intro hfive
  by_contra hgt
  exact no_weak_of_five_dvd hfive (by omega) h

#print axioms weak_primePower_lift
#print axioms weak_counterexample_restrictions

end BPSW
