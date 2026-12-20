import BPSW.RareSupply
import BPSW.GramParameters
import BPSW.GramRow
import BPSW.GramHigh

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramSupply


open Filter BPSW.BandFamily BPSW.BoxDyadic BPSW.SignalPhase BPSW.ArcTask
open BPSW.ArcGrid BPSW.PairTags BPSW.SignalBound

theorem eventual {s d K : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) :
    ∀ᶠ m : ℕ in atTop, ∀ (I : Finset ℕ) (P : ℕ → Finset ℕ),
      Family K (bits s m) I P → ∀ y, (tags I P y).Nonempty →
      ∀ V : ℕ, 2^(bits s m/d) ≤ V → ∀ T : Finset ℕ, T ⊆ Finset.Ioc V (2*V) →
      ∀ B : ℕ → ℝ, (∀ v ∈ T, |B v| ≤ (bits s m:ℝ)^2) →
      ∀ (G q : ℕ) [NeZero G] [NeZero q] (r : ℤ) (c : ℕ) (z x : ZMod q),
      let b := bits s m
      let E := rare b (freq (degree b)) (short G r (period b) (2^y) (tags I P y) z)
      (∑ k ∈ E, ‖right c (period b) V T B z x k‖^2) ≤ (period b:ℝ)*(b:ℝ)^6 := by
  let j := 3*d
  have hj : 2 ≤ j := by omega
  have hden : 0 < 32*j*d := by
    have : 0 < d := by omega
    unfold j
    positivity
  have ht := StairExchange.grows hs
  filter_upwards [ht.eventually (GramParameters.eventual hd),
    ht.eventually (eventually_ge_atTop 32),RareSupply.eventual hs hden hK (2*2^j)]
    with m hp hb hr
  intro I P hI y hy V hv T hT B hB G q hG hq r c z x b E
  let Q : ℕ := 2^(b/(32*j*d))
  obtain ⟨hQ,hpQ,hjQ,h4,hm,hv'⟩ := hp
  obtain ⟨hvQ,hvj⟩ := hv' V hv
  have he : E.card^(2*2^j) ≤ Q := hr I P hI y hy Q le_rfl G q r z
  have hM : (4*E.card)^(2^j) ≤ Q := by
    have hh : ((4*E.card)^(2^j))^2 ≤ Q^2 := by
      rw [← pow_mul,mul_comm (2^j),mul_pow,pow_two Q]
      exact Nat.mul_le_mul h4 he
    exact le_of_not_gt fun hn => (not_lt_of_ge hh) (Nat.pow_lt_pow_left hn (by decide))
  have hv0 : 0 < V := (by positivity : 0 < (2:ℕ)^(bits s m/d)).trans_le hv
  have hp : 2 ≤ period b := by unfold period; omega
  refine GramRight.bound hv0 hT hB ?_ c z x
  intro k hk
  refine GramRow.row hb hp hm (show E ⊆ freq (degree b) from Finset.filter_subset _ _) ?_ k hk
  intro u hu hu'
  exact GramHigh.bound hj hQ hp hpQ hjQ hvQ hu (hu'.trans (hm.trans hvj))
    (Finset.card_pos.mpr ⟨k,hk⟩) hM

end BPSW.GramSupply

#check @BPSW.GramSupply.eventual
#print axioms BPSW.GramSupply.eventual
