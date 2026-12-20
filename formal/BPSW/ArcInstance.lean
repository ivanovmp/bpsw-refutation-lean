import BPSW.ArcData
import BPSW.PairRough
import BPSW.PairShort

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.ArcInstance

theorem build {b k N H V Y p R w n : ℕ} {e : ℝ} {A S T : Finset ℕ}
    (hb : 197 ≤ b) (hx : 2*N = 2^b) (hk : 2 ≤ k) (hN : 2 ≤ N) (hR : 0 < R)
    (hC : FreezeBound.H N + SlotPrice.C w ≤ 197*(b:ℝ))
    (hn : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2)
    (hHV : 0 < H*V) (hhi : H*V ≤ N) (hlo : N ≤ 2*(H*V))
    (hsep : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hS : S ⊆ Finset.Icc 1 (2*H)) (hT : T ⊆ Finset.Icc 1 (2*V))
    (huv : ∀ u ∈ S, ∀ v ∈ T, N < u*v ∧ u*v ≤ 2*N)
    (hY : 0 < Y) (hA : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (hprime : ∀ a ∈ A, ∀ q : ℕ, q.Prime → q ∣ a → q ≤ w) :
    ArcData.Cell b (2*N) Y (H*V) A S T (ShiftTriangle.delta w (SlotPrice.C w))
      (FreezeFixed.beta N p R w n e) := by
  have axes (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ T) :
      u ∈ Finset.Icc 1 (2*N) ∧ v ∈ Finset.Icc 1 (2*N) := by
    have hu₁ := (Finset.mem_Icc.mp (hS hu)).1
    have hv₁ := (Finset.mem_Icc.mp (hT hv)).1
    have hvu := (huv u hu v hv).2
    exact ⟨Finset.mem_Icc.mpr ⟨hu₁, (Nat.le_mul_of_pos_right _ hv₁).trans hvu⟩,
      Finset.mem_Icc.mpr ⟨hv₁, (Nat.le_mul_of_pos_left _ hu₁).trans hvu⟩⟩
  refine {
    hb := by omega
    hx := hx
    hl := hHV
    hL := by omega
    hY := hY
    ha := hA
    hc := ?_
    hu := ?_
    lo := ?_
    short := ?_
    hd := ?_
  }
  · intro a ha u hu v hv hne
    obtain ⟨hu', hv'⟩ := axes u hu v hv
    have hD : ShiftTriangle.delta w (SlotPrice.C w) u ≠ 0 :=
      fun h => hne (by rw [h, zero_mul])
    have hB : FreezeFixed.beta N p R w n e v ≠ 0 :=
      fun h => hne (by rw [h, mul_zero])
    have huC := PairRough.delta_coprime (Finset.mem_Icc.mp hu').1 hD (hprime a ha)
    have hvC := PairRough.beta_coprime (Finset.mem_Icc.mp hv').1 hB (hprime a ha)
    exact huC.symm.mul_right hvC.symm
  · intro u hu v hv
    exact ⟨(show 1 < N by omega).trans (huv u hu v hv).1, (huv u hu v hv).2⟩
  · intro u hu v hv
    exact hhi.trans (huv u hu v hv).1.le
  · have hs := PairShort.min_mul (Y := 1) (Nat.one_le_pow _ _ (by decide)) hk hhi hsep
    rw [mul_one] at hs
    rcases le_total H V with h | h
    · exact ⟨2*H, by simpa only [min_eq_left h] using hs, Or.inl hS⟩
    · exact ⟨2*V, by simpa only [min_eq_right h] using hs, Or.inr hT⟩
  · intro u hu v hv
    obtain ⟨hu', hv'⟩ := axes u hu v hv
    rw [abs_mul]
    exact (mul_le_mul (PairRough.delta_bound hu' hC hb) (PairRough.beta_bound hN hR hv' hn)
      (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

end BPSW.ArcInstance

#check @BPSW.ArcInstance.build
#print axioms BPSW.ArcInstance.build