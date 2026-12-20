import BPSW.PrimeGuards

namespace BPSW

/-- The extreme variants have the same prime acceptances, even before the
remaining ordinary-Lucas congruence has been established universally. -/
theorem prime_acceptsSS_iff_WW {p : ℕ} (hp : Nat.Prime p) :
    AcceptsSS p ↔ AcceptsWW p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  · exact (prime_acceptsSS_iff_selected_ordinaryLucas hp hp2).trans
      (prime_acceptsWW_iff_selected_ordinaryLucas hp hp2).symm

/-- This is the valid direction of universal correctness transfer. -/
theorem correctSS_of_correctWW (h : Correct AcceptsWW) : Correct AcceptsSS := by
  intro n
  constructor
  · intro hn
    exact (h n).mp (acceptsSS_implies_WW hn)
  · intro hn
    exact (prime_acceptsSS_iff_WW hn).mpr ((h n).mpr hn)

theorem correctSW_of_correctWW (h : Correct AcceptsWW) : Correct AcceptsSW := by
  intro n
  exact ⟨fun hn => (h n).mp (acceptsSW_implies_WW hn),
    fun hn => acceptsSS_implies_SW ((correctSS_of_correctWW h n).mpr hn)⟩

theorem correctWS_of_correctWW (h : Correct AcceptsWW) : Correct AcceptsWS := by
  intro n
  exact ⟨fun hn => (h n).mp (acceptsWS_implies_WW hn),
    fun hn => acceptsSS_implies_WS ((correctSS_of_correctWW h n).mpr hn)⟩

/-- A strong composite counterexample refutes every weaker variant. -/
theorem counterexampleSW_of_counterexampleSS (h : HasCounterexample AcceptsSS) :
    HasCounterexample AcceptsSW := by
  obtain ⟨n, hn, hnp⟩ := h
  exact ⟨n, acceptsSS_implies_SW hn, hnp⟩

theorem counterexampleWS_of_counterexampleSS (h : HasCounterexample AcceptsSS) :
    HasCounterexample AcceptsWS := by
  obtain ⟨n, hn, hnp⟩ := h
  exact ⟨n, acceptsSS_implies_WS hn, hnp⟩

#print axioms prime_acceptsSS_iff_WW
#print axioms correctSS_of_correctWW
#print axioms correctSW_of_correctWW
#print axioms correctWS_of_correctWW
#print axioms counterexampleSW_of_counterexampleSS
#print axioms counterexampleWS_of_counterexampleSS

end BPSW
