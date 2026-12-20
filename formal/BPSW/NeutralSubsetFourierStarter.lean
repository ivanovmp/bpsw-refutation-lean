import BPSW.NeutralSubsetFourier
import BPSW.SimultaneousNeighbours

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.NeutralSubsetFourierStarter

open BPSW.NeutralSubsetFourier

/-- A neutral subset in any finite group mapping to the units gives the
neutral product required by the finite starter theorem. -/
theorem exists_starter_subset_bpswSS_of_fourier {G : Type*} [CommGroup G] [Fintype G]
    {a : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haS : a ∉ S)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (g : ℕ → G) (φ : G →* (ZMod ((a ^ 2 - 1) / 2))ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod ((a ^ 2 - 1) / 2)) = (p : ZMod ((a ^ 2 - 1) / 2)))
    (hBound :
      (∑ χ ∈ Finset.univ.erase (1 : AddChar (Additive G) ℂ),
        ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) + (Fintype.card G : ℝ) <
        (2 : ℝ) ^ S.card) :
    ∃ J : Finset ℕ, J ⊆ S ∧ J.Nonempty ∧ (∏ p ∈ J, p) ≡ 1 [MOD (a ^ 2 - 1) / 2] ∧
      bpswSS (a * ∏ p ∈ J, p) = true ∧ ¬ (a * ∏ p ∈ J, p).Prime := by
  obtain ⟨J, hJS, hJ, hNeutral⟩ := exists_nonempty_neutral_subset_of_fourier S g hBound
  let M := (a ^ 2 - 1) / 2
  let ρ : G →* ZMod M := (Units.coeHom (ZMod M)).comp φ
  have hReduce : ((∏ p ∈ J, p : ℕ) : ZMod M) = 1 := calc
    ((∏ p ∈ J, p : ℕ) : ZMod M) = ∏ p ∈ J, (p : ZMod M) := Nat.cast_prod (fun p : ℕ => p) J
    _ = ∏ p ∈ J, ρ (g p) := Finset.prod_congr rfl fun p hp => (hLabels p (hJS hp)).symm
    _ = ρ (∏ p ∈ J, g p) := (map_prod ρ g J).symm
    _ = 1 := by rw [hNeutral, map_one]
  have hResidue : (∏ p ∈ J, p) ≡ 1 [MOD M] :=
    (ZMod.natCast_eq_natCast_iff _ 1 M).mp (by simpa only [Nat.cast_one] using hReduce)
  have hStarter := SimultaneousNeighbours.starter_neighbours_bpswSS ha ha40
    (fun h => haS (hJS h)) hJ (fun p hp => hPrime p (hJS hp)) hResidue
  exact ⟨J, hJS, hJ, hResidue, hStarter.1, hStarter.2⟩

end BPSW.NeutralSubsetFourierStarter

#check @BPSW.NeutralSubsetFourierStarter.exists_starter_subset_bpswSS_of_fourier
#print axioms BPSW.NeutralSubsetFourierStarter.exists_starter_subset_bpswSS_of_fourier
