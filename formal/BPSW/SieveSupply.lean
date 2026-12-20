import BPSW.SieveTransition

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveMain BPSW.SieveEnvelope BPSW.SieveSample BPSW.HitDesign
open BPSW.SieveSpectral BPSW.SievePrimitive BPSW.SieveAverage BPSW.SieveTransition
open BPSW.NegFifteenFullNeighbours BPSW.SieveCoset BPSW.SieveLift BPSW.MasterAverage

namespace BPSW.SieveSupply

def Geometry (T Q : Finset ℕ) (D d P z N h E A L n Y : ℕ) (w v : ℕ → ℝ)
    (except : Packet → Prop) (t e K : ℝ) :=
  Frame Q D d P z N ∧
  ∀ b : ℕ, b.Coprime d → Residues b → safe d b →
  ∀ H : Subgroup (ZMod (modulus Q))ˣ, powers H E →
    H.index ≤ L^2 * Nat.card {y : (ZMod (modulus Q))ˣ // y^E = 1} →
    ∀ x : (ZMod (modulus Q))ˣ, ∃ c : ℝ,
      Shape T Q D d P z h w (weight v b d A H x) except c ∧
      K * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤ (c * ∑ a ∈ T, w a) / (4 * factor z) ∧
      c * (t + (∑ a ∈ T, w a) * invSum Q) +
        ((indices (primes d P z Q) z).card + (Q.card:ℝ)) * (h * e) ≤
          (c * ∑ a ∈ T, w a) / (4 * factor z)

variable {ι : Type*} [Fintype ι] {d : ℕ} (G : Pool ι d)
    {T B : Finset ℕ} {D P z N h E A L n Y : ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w v : ℕ → ℝ} {e t K : ℝ} {except : Packet → Prop}

/-- Only estimates on the raw weight, quotient representations
and explicit scalar inequalities enter the auxiliary sampling event. -/
theorem supply (hd : SievePaid.small ∣ d) (hz : 1 < z)
    (hD : 0 < D) (hdiv : SievePaid.small ∣ D)
    (hw : ∀ a ∈ T, 0 ≤ w a) (hv : Raw T P v K)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e) (ht : 0 < t)
    (hi : ∀ i ∈ I, feasible D i.1) (hb : ∀ j ∈ B, feasible D j)
    (hr : RawBound T w D N I u B e except)
    (hm : budget D I Sigma.fst (fun i => (factor z + G.K) / t * u i) +
      budget D B id (fun _ => (↑(z^441 : ℕ) : ℝ)) ≤ 1/100)
    (hg : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      Geometry T Q D d P z N h E A L n Y w v except t e K) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  refine simultaneous G I Sigma.fst (fun i => (factor z + G.K) / t * u i)
    B id (↑(z^441 : ℕ) : ℝ) hdiv hD hi ?_ hb (by positivity) hm _ ?_
  · intro i h
    exact mul_nonneg (div_nonneg (add_nonneg (factor_pos hz).le
      (Nat.cast_nonneg _)) ht.le) (hu i h)
  intro S hs hc hbad hk Q hq
  obtain ⟨hf,hh⟩ := hg Q (hq.trans hs) ((Finset.card_le_card hq).trans hk)
  refine SieveLower.lists hv hf.prime hd hz ?_
  intro b hcop hres hsafe H hp hidx x
  obtain ⟨c,hshape,hsize,herr⟩ := hh b hcop hres hsafe H hp hidx x
  exact ⟨_,mul_nonneg hshape.pos (Finset.sum_nonneg hw),hsize,
    (loss_le hf hq hk hd hz hw hu he hshape hr ht hc hbad).trans herr⟩

end BPSW.SieveSupply

#check @BPSW.SieveSupply.supply
#print axioms BPSW.SieveSupply.supply
