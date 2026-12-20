import BPSW.MinorCount

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open BPSW.MinorCell BPSW.MinorCount BPSW.ArcGate

namespace BPSW.MinorPrimitive

variable {b N k v y L V a c : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ} {z : ℤ}

theorem left (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) {p : Pair}
    (hp : p ∈ layer a c S T D B z) (Δ : ℕ) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 2^v) :
    (Δ*c*p.1.1).Coprime p.2.2 := by
  have hz0 := (MinorCount.reversible h ha ha' hc hc' hac hz hp).1
  obtain ⟨hp0, hw, he⟩ := Finset.mem_filter.mp hp
  have hs := (Finset.mem_product.mp (Finset.mem_product.mp hp0).2).2
  simp only [MinorCount.wt, mul_ne_zero_iff] at hw
  have hs' := h.roughR _ hs hw.2.2
  have hlim := (MinorCount.limits h).1
  have ht : t c a (p.2.1*p.2.2) (p.1.2*p.1.1) = -z := by
    unfold MinorCount.det t at he
    unfold t
    push_cast at he ⊢
    linear_combination -he
  have ht0 : t c a (p.2.1*p.2.2) (p.1.2*p.1.1) ≠ 0 := by
    rw [ht]
    exact neg_ne_zero.mpr hz0
  have htw : |t c a (p.2.1*p.2.2) (p.1.2*p.1.1)| ≤ (↑(2^v:ℕ):ℤ) := by
    rw [ht, abs_neg]
    exact hz.trans (Int.ofNat_le.mpr (by omega))
  have hsu := MinorDet.coprime hs' ht0 htw
  have hsc := MinorDet.small hs' hc (by omega : c ≤ 2^v)
  have hsΔ := MinorDet.small hs' hΔ hΔ'
  exact (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨hsΔ,hsc⟩,hsu⟩).symm

end BPSW.MinorPrimitive

#check @BPSW.MinorPrimitive.left
#print axioms BPSW.MinorPrimitive.left
