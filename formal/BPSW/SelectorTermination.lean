import BPSW.PrimeSelector
import BPSW.CompositeSelector
import Mathlib.Data.List.Range

namespace BPSW

def StopAt (n j : ℕ) : Prop :=
  ¬ NoProperFactorAt n j ∨ jacobiSym (selfridgeD j) n = -1

instance (n j : ℕ) : Decidable (StopAt n j) := by
  unfold StopAt NoProperFactorAt
  infer_instance

/-- A proved search bound: the actual guarded selector stops below index 2n. -/
theorem exists_stop_lt_two_mul {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hneq : n ≠ 9) : ∃ j : ℕ, j < 2 * n ∧ StopAt n j := by
  by_cases hp : n.Prime
  · obtain ⟨j, hj, hJ⟩ := prime_exists_selfridge_nonresidue_lt hp (by omega)
    exact ⟨j, hj, Or.inr hJ⟩
  · obtain ⟨j, hj, hg⟩ := composite_selector_has_stop hn hodd hneq hp
    exact ⟨j, by omega, Or.inl hg⟩

/-- A total finite search; the bound is justified above, not arbitrary fuel. -/
def boundedFirstStop (n : ℕ) : Option ℕ :=
  (List.range (2 * n)).find? (fun j => decide (StopAt n j))

theorem boundedFirstStop_ne_none {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hneq : n ≠ 9) : boundedFirstStop n ≠ none := by
  obtain ⟨j, hj, hs⟩ := exists_stop_lt_two_mul hn hodd hneq
  intro hempty
  have hnone := List.find?_eq_none.mp hempty
  have hnot := hnone j (List.mem_range.mpr hj)
  exact hnot (by simpa using hs)

theorem boundedFirstStop_eq_some_iff {n k : ℕ} :
    boundedFirstStop n = some k ↔
      StopAt n k ∧ k < 2 * n ∧ ∀ j < k, ¬ StopAt n j := by
  unfold boundedFirstStop
  rw [List.find?_eq_some_iff_getElem]
  simp

/-- A non-rejecting returned stop is exactly a first guarded Selfridge parameter. -/
theorem selected_of_boundedFirstStop {n k : ℕ}
    (hfind : boundedFirstStop n = some k) (hguard : NoProperFactorAt n k) :
    Selected n k := by
  obtain ⟨hstop, _hbound, hbefore⟩ := boundedFirstStop_eq_some_iff.mp hfind
  have hjac : jacobiSym (selfridgeD k) n = -1 := hstop.resolve_left (not_not.mpr hguard)
  refine ⟨⟨hjac, ?_⟩, ?_⟩
  · intro j hj hJ
    exact hbefore j hj (Or.inr hJ)
  · intro j hj
    rcases lt_or_eq_of_le hj with hjlt | rfl
    · by_contra hg
      exact hbefore j hjlt (Or.inl hg)
    · exact hguard

/-- Conversely, any selected parameter within the proved range is what the search returns. -/
theorem boundedFirstStop_of_selected {n k : ℕ} (h : Selected n k) (hlt : k < 2 * n) :
    boundedFirstStop n = some k := by
  apply boundedFirstStop_eq_some_iff.mpr
  refine ⟨Or.inr h.1.1, hlt, ?_⟩
  intro j hj hstop
  rcases hstop with hg | hJ
  · exact hg (h.2 j (Nat.le_of_lt hj))
  · exact h.1.2 j hj hJ

theorem selected_index_lt_two_mul {n k : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hneq : n ≠ 9) (h : Selected n k) : k < 2 * n := by
  obtain ⟨j, hj, hs⟩ := exists_stop_lt_two_mul hn hodd hneq
  have hkj : k ≤ j := by
    by_contra hnot
    have hjk : j < k := by omega
    rcases hs with hg | hJ
    · exact hg (h.2 j (Nat.le_of_lt hjk))
    · exact h.1.2 j hjk hJ
  omega

/-- On the domain reaching the selector, finite search and the relational
specification agree, including the proper-gcd rejection at the stopping index. -/
theorem selected_iff_boundedFirstStop {n k : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hneq : n ≠ 9) : Selected n k ↔
      boundedFirstStop n = some k ∧ NoProperFactorAt n k := by
  constructor
  · intro h
    exact ⟨boundedFirstStop_of_selected h (selected_index_lt_two_mul hn hodd hneq h),
      h.2 k (le_refl k)⟩
  · rintro ⟨hfind, hguard⟩
    exact selected_of_boundedFirstStop hfind hguard

#print axioms exists_stop_lt_two_mul
#print axioms boundedFirstStop_ne_none
#print axioms selected_of_boundedFirstStop
#print axioms boundedFirstStop_of_selected
#print axioms selected_iff_boundedFirstStop

end BPSW
