import BPSW.Acceptances
import BPSW.PrimeSelector
import BPSW.PrimeBase
import BPSW.LucasDomain

/-! Prime input guards and an exact reduction of prime acceptance to Lucas U. -/

namespace BPSW

theorem prime_inputGuards_of_selected {p k : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hk : Selected p k) : InputGuards p k := by
  refine ⟨?_, hp.odd_of_ne_two hp2, ?_, hk, prime_selectedCore_Q_coprime hp hk.1⟩
  · have := hp.two_le
    omega
  · exact fun a => selectedCore_input_ne_square hk.1 a

/-- Every prime input beyond the separately accepted input 2 reaches parameters
passing every shared guard, with first-parameter index less than 2p. -/
theorem prime_exists_inputGuards_lt {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∃ k : ℕ, k < 2 * p ∧ InputGuards p k := by
  obtain ⟨k, hlt, hk⟩ := prime_exists_selected_lt hp hp2
  exact ⟨k, hlt, prime_inputGuards_of_selected hp hp2 hk⟩

/-- On odd primes the sole remaining weak acceptance obligation is the actual
ordinary Lucas congruence at the actual selected Selfridge parameter. -/
theorem prime_acceptsWW_iff_selected_ordinaryLucas {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) : AcceptsWW p ↔
      ∃ k, Selected p k ∧ OrdinaryLucas p 1 (selfridgeQ k : ZMod p) := by
  constructor
  · rintro (h2 | ⟨k, hg, _hb, hL⟩)
    · exact False.elim (hp2 h2)
    · exact ⟨k, hg.2.2.2.1, hL⟩
  · rintro ⟨k, hk, hL⟩
    exact Or.inr ⟨k, prime_inputGuards_of_selected hp hp2 hk,
      prime_implies_fermat2 hp hp2, hL⟩

/-- The corresponding strong prime acceptance has exactly the same remaining
Lucas obligation; strengthening either component loses no prime acceptances. -/
theorem prime_acceptsSS_iff_selected_ordinaryLucas {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) : AcceptsSS p ↔
      ∃ k, Selected p k ∧ OrdinaryLucas p 1 (selfridgeQ k : ZMod p) := by
  constructor
  · rintro (h2 | ⟨k, hg, _hb, hL⟩)
    · exact False.elim (hp2 h2)
    · exact ⟨k, hg.2.2.2.1, strongLucas_implies_ordinaryLucas hL⟩
  · rintro ⟨k, hk, hL⟩
    exact Or.inr ⟨k, prime_inputGuards_of_selected hp hp2 hk,
      prime_implies_strongMR2 hp hp2, prime_ordinaryLucas_implies_strongLucas hp hL⟩

#print axioms prime_inputGuards_of_selected
#print axioms prime_exists_inputGuards_lt
#print axioms prime_acceptsWW_iff_selected_ordinaryLucas
#print axioms prime_acceptsSS_iff_selected_ordinaryLucas

end BPSW
