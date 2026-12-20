import BPSW.GramFinish
import BPSW.Main

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.Resolution


/-- The guarded strong test accepts a composite. -/
theorem not_correct_ss : ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorRowsClosure.not_correct_ss GramFinish.gram

/-- A single natural number with a proper divisor passes all four original
Boolean tests. The theorem gives existence without evaluating the number. -/
theorem common_composite :
    ∃ n m : ℕ, 1 < m ∧ m < n ∧ m ∣ n ∧ ¬ Nat.Prime n ∧
      bpswSS n = true ∧ bpswWW n = true ∧ bpswSW n = true ∧ bpswWS n = true := by
  obtain ⟨n,hn,hp⟩ := bpswSS_incorrect_iff_counterexample.mp not_correct_ss
  have hs := (bpswSS_spec n).mp hn
  have h2 : 2 ≤ n := by
    rcases hs with h | ⟨_,hg,_⟩
    · exact h.ge
    · exact (by decide : 2 ≤ 3).trans hg.1
  obtain ⟨m,hd,hm,hl⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
  exact ⟨n,m,hm,hl,hd,hp,hn,bpswSS_implies_WW hn,
    (bpswSW_spec n).mpr (acceptsSS_implies_SW hs),
    (bpswWS_spec n).mpr (acceptsSS_implies_WS hs)⟩

theorem not_correct_ww : ¬ ∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n :=
  fun h => not_correct_ss (bpswSS_correct_of_bpswWW_correct h)

theorem not_correct_sw : ¬ ∀ n : ℕ, bpswSW n = true ↔ Nat.Prime n := by
  obtain ⟨n,_,_,_,_,hp,_,_,hs,_⟩ := common_composite
  exact fun h => hp ((h n).mp hs)

theorem not_correct_ws : ¬ ∀ n : ℕ, bpswWS n = true ↔ Nat.Prime n := by
  obtain ⟨n,_,_,_,_,hp,_,_,_,hs⟩ := common_composite
  exact fun h => hp ((h n).mp hs)

end BPSW.Resolution

#check @BPSW.Resolution.not_correct_ss
#check @BPSW.Resolution.common_composite
#check @BPSW.Resolution.not_correct_ww
#check @BPSW.Resolution.not_correct_sw
#check @BPSW.Resolution.not_correct_ws
#print axioms BPSW.Resolution.not_correct_ss
#print axioms BPSW.Resolution.common_composite
#print axioms BPSW.Resolution.not_correct_ww
#print axioms BPSW.Resolution.not_correct_sw
#print axioms BPSW.Resolution.not_correct_ws
