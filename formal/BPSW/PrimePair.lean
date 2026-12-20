import BPSW.PrimeCharge
import BPSW.PoolNumeric

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSelect BPSW.PrimeCharge

namespace BPSW.PrimePair

variable {X L D R Z Q j : ℕ} {S : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ}
    {H Y : ℝ}

noncomputable def upper (X D Z Q j N : ℕ) (ρ H Y : ℝ) :=
  (N:ℝ) * (((D:ℝ)^2*Real.log X)/ρ + X*((D:ℝ)^2*Real.log X)*H) +
    ((2 * PrimeCharge.fee X Y)^2 *
      (24*((j:ℝ) * (7056 / Real.log Z))^2+24*(1+Real.log X)^2/Q)) * Real.exp 16

theorem energy (s : Data b w X) (cov : PoolShort.Cover b L) (hx : 1 ≤ X)
    (hp : Primes b.I) (hi : ∀ i ∈ b.I, w i ⊆ S)
    (hs : ∀ r ∈ S, r.Prime ∧ Z < r ∧ r ≤ X ∧ r ∉ b.M ∧ Y ≤ (X:ℝ)/(L*r))
    (hw : ∀ i ∈ b.I, (w i).card ≤ D)
    (ht : ∀ i ∈ b.I, (2:ℝ)^(labels b i).card / L ≤ H)
    (hq : 0 < Q) (hz : 1 < Z) (hl : Q^2 ≤ Z) (hj : X ≤ Z*2^j) (hy : 1 < Y) :
    cost (draw b) (logsum w) ≤ upper X D Z Q j b.I.card b.ρ H Y := by
  refine PoolNumeric.energy s cov hx hi (fun r hr =>
    ⟨(hs r hr).1.one_lt,(hs r hr).2.2.1⟩) hw ht hq ?_ ?_
  · refine fun m hm h => reciprocal hz hl (fun r hr => ?_) hm h
    obtain ⟨hr',hv,hu,_⟩ := hs r hr
    exact ⟨hr',hv,hu.trans hj⟩
  · intro F hF r hr
    obtain ⟨hr',_,_,hn,he⟩ := hs r hr
    exact charges s hp hF hr' hn hy he

end BPSW.PrimePair

#check @BPSW.PrimePair.energy
#print axioms BPSW.PrimePair.energy
