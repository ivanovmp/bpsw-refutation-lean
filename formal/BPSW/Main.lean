import BPSW.Executable
import BPSW.PrimeLucas
import BPSW.LogicalRelations
import BPSW.Restrictions
import BPSW.D5Conflict

/-! Verified partial results for actual total Boolean reference tests.
No theorem here asserts universal soundness or provides a BPSW counterexample. -/

namespace BPSW

theorem bpswSS_accepts_prime {p : ℕ} (hp : Nat.Prime p) : bpswSS p = true :=
  (bpswSS_spec p).mpr (completeSS p hp)

theorem bpswSW_accepts_prime {p : ℕ} (hp : Nat.Prime p) : bpswSW p = true :=
  (bpswSW_spec p).mpr (completeSW p hp)

theorem bpswWS_accepts_prime {p : ℕ} (hp : Nat.Prime p) : bpswWS p = true :=
  (bpswWS_spec p).mpr (completeWS p hp)

theorem bpswWW_accepts_prime {p : ℕ} (hp : Nat.Prime p) : bpswWW p = true :=
  (bpswWW_spec p).mpr (completeWW p hp)

theorem bpswSS_implies_WW {n : ℕ} (h : bpswSS n = true) : bpswWW n = true :=
  (bpswWW_spec n).mpr (acceptsSS_implies_WW ((bpswSS_spec n).mp h))

/-- The correct direction of transfer, stated on executable tests. -/
theorem bpswSS_correct_of_bpswWW_correct
    (h : ∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n) :
    ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  intro n
  exact ⟨fun hn => (h n).mp (bpswSS_implies_WW hn), bpswSS_accepts_prime⟩

theorem bpswWW_counterexample_of_bpswSS_counterexample
    (h : ∃ n : ℕ, bpswSS n = true ∧ ¬ Nat.Prime n) :
    ∃ n : ℕ, bpswWW n = true ∧ ¬ Nat.Prime n := by
  obtain ⟨n, hn, hnp⟩ := h
  exact ⟨n, bpswSS_implies_WW hn, hnp⟩

theorem bpswWW_correct_iff_sound :
    (∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n) ↔
      (∀ n : ℕ, bpswWW n = true → Nat.Prime n) := by
  exact ⟨fun h n => (h n).mp, fun h n => ⟨h n, bpswWW_accepts_prime⟩⟩

theorem bpswSS_correct_iff_sound :
    (∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n) ↔
      (∀ n : ℕ, bpswSS n = true → Nat.Prime n) := by
  exact ⟨fun h n => (h n).mp, fun h n => ⟨h n, bpswSS_accepts_prime⟩⟩

theorem bpswWW_incorrect_iff_counterexample :
    (¬ ∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n) ↔
      ∃ n : ℕ, bpswWW n = true ∧ ¬ Nat.Prime n := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    intro n
    refine ⟨?_, bpswWW_accepts_prime⟩
    intro ha
    by_contra hnp
    exact hnone ⟨n, ha, hnp⟩
  · rintro ⟨n, ha, hnp⟩ h
    exact hnp ((h n).mp ha)

theorem bpswSS_incorrect_iff_counterexample :
    (¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n) ↔
      ∃ n : ℕ, bpswSS n = true ∧ ¬ Nat.Prime n := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    intro n
    refine ⟨?_, bpswSS_accepts_prime⟩
    intro ha
    by_contra hnp
    exact hnone ⟨n, ha, hnp⟩
  · rintro ⟨n, ha, hnp⟩ h
    exact hnp ((h n).mp ha)

theorem bpswWW_factor_restrictions {n : ℕ} (h : bpswWW n = true) :
    ¬ 9 ∣ n ∧ ¬ 49 ∣ n ∧ (5 ∣ n → n ≤ 5) :=
  weak_counterexample_restrictions ((bpswWW_spec n).mp h)

#print axioms bpswSS_accepts_prime
#print axioms bpswWW_accepts_prime
#print axioms bpswSS_correct_of_bpswWW_correct
#print axioms bpswWW_counterexample_of_bpswSS_counterexample
#print axioms bpswWW_correct_iff_sound
#print axioms bpswSS_correct_iff_sound
#print axioms bpswWW_incorrect_iff_counterexample
#print axioms bpswSS_incorrect_iff_counterexample
#print axioms bpswWW_factor_restrictions

end BPSW
