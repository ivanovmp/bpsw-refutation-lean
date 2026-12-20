import BPSW.SieveAverage

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveMain BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveRadical BPSW.SieveEnvelope BPSW.SievePrimitive BPSW.SieveAverage

namespace BPSW.SieveSpectral

variable {Q S T B : Finset ℕ} {D d P z M : ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w : ℕ → ℝ} {e : ℝ} {except : Packet → Prop}

def Upper (T : Finset ℕ) (w : ℕ → ℝ) (M : ℕ) (I : Finset Packet) (u : Packet → ℝ)
    (e : ℝ) (except : Packet → Prop) :=
  ∀ i : Packet, 1 < i.1 → i.1 ∣ M → i.2.IsPrimitive → ¬except i →
    ‖SievePrimitive.sum T w i‖ ≤ SieveBound.charge I u i + e

/-- All input estimates concern the same raw weight before masking
at the exceptional prime. No lower estimate for a single residue
class is assumed. The set B is a set of conductors. -/
def RawBound (T : Finset ℕ) (w : ℕ → ℝ) (D N : ℕ) (I : Finset Packet)
    (u : Packet → ℝ) (B : Finset ℕ) (e : ℝ) (except : Packet → Prop) :=
  ∀ i : Packet, 1 < i.1 → feasible D i.1 → i.1 ≤ N → i.2.IsPrimitive → ¬except i →
    i.1 ∉ B → ‖SievePrimitive.sum T w i‖ ≤ SieveBound.charge I u i + e

theorem upper {W : Finset ℕ} {N : ℕ}
    (hQ : Primes Q) (hW : Primes W) (hs : Q ⊆ S)
    (hd : ∀ p ∈ Q, ¬p ∣ D) (hw : ∀ p ∈ W, ¬p ∣ D)
    (hD : 0 < D) (hN : D * modulus Q * modulus W ≤ N)
    (hm : modulus W ≤ M ∨ W ⊆ S) (hM : 1 ≤ M)
    (hb : ∀ n ∈ B, M * cost D n S < 1)
    (h : RawBound T w D N I u B e except) :
    Upper T w (D * modulus Q * modulus W) I u e except := by
  intro i hi hdiv hp he
  have hn := lt_trans Nat.zero_lt_one hi
  have hl := size hQ hW hd hw hn hD hdiv
  have hh := Nat.le_of_dvd (mul_pos (mul_pos hD
    (Finset.prod_pos fun p hv => (hQ p hv).pos))
    (Finset.prod_pos fun p hv => (hW p hv).pos)) hdiv
  refine h i hi ⟨hn,hl⟩ (hh.trans hN) hp he ?_
  intro hbad
  apply not_le.mpr (hb _ hbad)
  rcases hm with hm | hm
  · exact SieveReach.charge hQ hW hs hdiv hm
  · have hh' : required D i.fst \ S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp' => ?_
      exact (Finset.mem_sdiff.mp hp').2 (hm (missing hQ hW hs hdiv hp'))
    simpa [cost,g,hh'] using (show (1:ℝ) ≤ M by exact_mod_cast hM)

theorem tail_le (hQ : Primes Q) (hs : Q ⊆ S) (hd : SievePaid.small ∣ d)
    (hz : 1 < z) (P D : ℕ) (hu : ∀ i ∈ I, 0 ≤ u i) :
    tail (indices (primes d P z Q) z) Q D I u ≤
      (factor z + S.card) * totalCost D I Sigma.fst u S := by
  rw [expand,totalCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc,mul_comm (factor z + _)]
  exact mul_le_mul_of_nonneg_right (envelope hQ hs hd hz P D i.1) (hu i hi)

theorem tail_scale (hQ : Primes Q) (hs : Q ⊆ S) (hd : SievePaid.small ∣ d)
    (hz : 1 < z) (P D : ℕ) (hu : ∀ i ∈ I, 0 ≤ u i) {K : ℕ} (hk : S.card ≤ K)
    {t : ℝ} (ht : 0 < t)
    (hc : totalCost D I Sigma.fst (fun i => (factor z + K) / t * u i) S < 1) :
    tail (indices (primes d P z Q) z) Q D I u ≤ t := by
  refine (tail_le hQ hs hd hz P D hu).trans ?_
  have hn : 0 ≤ totalCost D I Sigma.fst u S :=
    Finset.sum_nonneg fun i hi => mul_nonneg (pos _ _ _) (hu i hi)
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr hk)) hn).trans ?_
  have he : totalCost D I Sigma.fst (fun i => (factor z + K) / t * u i) S =
      ((factor z + K) * totalCost D I Sigma.fst u S) / t := by
    simp only [totalCost,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,div_lt_iff₀ ht,one_mul] at hc
  exact hc.le

end BPSW.SieveSpectral

#check @BPSW.SieveSpectral.upper
#check @BPSW.SieveSpectral.tail_le
#check @BPSW.SieveSpectral.tail_scale
#print axioms BPSW.SieveSpectral.upper
#print axioms BPSW.SieveSpectral.tail_le
#print axioms BPSW.SieveSpectral.tail_scale
