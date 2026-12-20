import BPSW.SieveSubtract
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCoset BPSW.SieveClass BPSW.SieveLists
open BPSW.ShortPair BPSW.ShortRange BPSW.ShortCount BPSW.ShortSieve BPSW.SieveSubtract

namespace BPSW.SieveScreen

variable {T Q : Finset ℕ} {d z b A P r : ℕ}
    {H : Subgroup (ZMod (modulus Q))ˣ} {x : (ZMod (modulus Q))ˣ}
    {w : ℕ → ℝ} {K : ℝ}

/-- P is omitted from the small-prime sieve if it is already handled
by the raw weight. P = 1 is allowed. -/
def primes (d P z : ℕ) (Q : Finset ℕ) :=
  (Finset.range (z+1)).filter fun p => p.Prime ∧ ¬p ∣ d ∧ ¬p ∣ modulus Q ∧ p ≠ P

noncomputable def density (p : ℕ) : ℝ := 2 / ((p:ℝ)-1)

theorem local_bounds (hd : 12 ∣ d) {p : ℕ} (h : p ∈ primes d P z Q) :
    0 ≤ density p ∧ density p ≤ 1/2 ∧ density p ≤ 3/p := by
  obtain ⟨_,hp,hnd,_⟩ := Finset.mem_filter.mp h
  have hh : 5 ≤ p := by
    by_contra! hlt
    have hu : p ∣ 12 := by
      have := hp.two_le
      interval_cases p <;> decide
    exact hnd (hu.trans hd)
  have he : (5:ℝ) ≤ p := by exact_mod_cast hh
  have hpos : (0:ℝ) < p - 1 := by linarith
  unfold density
  refine ⟨by positivity, (div_le_iff₀ hpos).mpr (by linarith),
    (div_le_div_iff₀ hpos (by linarith)).mpr (by linarith)⟩

noncomputable def weight (w : ℕ → ℝ) (b d A : ℕ)
    (H : Subgroup (ZMod (modulus Q))ˣ) (x : (ZMod (modulus Q))ˣ) (a : ℕ) :=
  if a ≡ b [MOD d^2] ∧ meets a H x A then w a else 0

structure Raw (T : Finset ℕ) (P : ℕ) (w : ℕ → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  bounds : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ K
  support : ∀ a ∈ T, 0 < w a → a.Prime ∧ (P.Prime → ¬P ∣ a^2-1)

theorem screen (hw : Raw T P w K) (hQ : Primes Q)
    (b d z A : ℕ) (H : Subgroup (ZMod (modulus Q))ˣ) (x : (ZMod (modulus Q))ˣ) :
    Screen T (primes d P z Q) Q b d z A H x (weight w b d A H x) K := by
  refine ⟨hw.pos.le,hQ,?_,?_⟩
  · intro a ha
    unfold weight
    split
    · exact hw.bounds a ha
    · exact ⟨le_rfl,hw.pos.le⟩
  · intro a ha hp
    unfold weight at hp
    split at hp
    · next hu =>
      obtain ⟨hpr,havoid⟩ := hw.support a ha hp
      refine ⟨hpr,hu.1,hu.2,?_⟩
      intro p pp hle hd hq hdiv
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),pp,hd,hq,
        fun h => havoid (h ▸ pp) (h ▸ hdiv)⟩
    · exact False.elim (lt_irrefl _ hp)

theorem weights (hd : 12 ∣ d) (P z : ℕ) (Q : Finset ℕ) (hz : 1 ≤ z) (hr : Even r) :
    ∃ a : Pack (primes d P z Q) (z^(2*r+4)) z, Valid a ∧ Error a density (ShortTail.fee r) := by
  exact uniform z hz _ (fun p hp => (Finset.mem_filter.mp hp).2.1)
    (fun p hp => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)) r hr
    density (fun _ h => local_bounds hd h)

end BPSW.SieveScreen

#check @BPSW.SieveScreen.local_bounds
#check @BPSW.SieveScreen.screen
#check @BPSW.SieveScreen.weights
#print axioms BPSW.SieveScreen.local_bounds
#print axioms BPSW.SieveScreen.screen
#print axioms BPSW.SieveScreen.weights
