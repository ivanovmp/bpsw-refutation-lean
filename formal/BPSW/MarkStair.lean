import BPSW.MarkTriangle
import BPSW.MarkDominate

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkStair

open BPSW.StairTriangle BPSW.MarginCut

open BPSW.SlotPrice BPSW.ShiftTriangle BPSW.MarkLoss BPSW.MarkInterval BPSW.PrimeMask
open BPSW.FreezeBound BPSW.FreezeFixed BPSW.SlotReplace

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z N b k q p R n : ℕ} {e A η : ℝ}
variable {G : Weight}

theorem bound (hn : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k) (hN : 2 ≤ N) (hR : 0 < R) (hw : 1 < w) (hz : w ≤ z)
    (hl : z ≤ 2^k) (hl' : w^2 ≤ 2^k) (hs : S ⊆ mask 1 w)
    (hp : ∀ q ∈ S, 5 ≤ q) (hi : ∀ i ∈ I, P i ⊆ S)
    (hf : MarkInterval.fee (H N) w z (2^k) I P S ≤ η) (he : 0 ≤ η)
    (ha : 0 ≤ A) (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hh : 6*(n:ℝ) ≤ H N) :
    let D' := delta w (C w)
    let β := beta N p R w n e
    |stair N b k (2^q) (term G D' β) -
      stair N b k (2^q) (term (fun i => G i * Z I P (i-1)) D' β)| ≤ 2*A*η*budget n R e := by
  let D' := delta w (C w)
  let β := beta N p R w n e
  let D₀ (u : ℕ) := if u ∈ lost b k then 0 else D' u
  have hd (u : ℕ) : |D₀ u| ≤ |D' u| := by
    unfold D₀
    split
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  have hL (u : ℕ) (hu : 1 ≤ u) (hu' : u ≤ 2^k) : D₀ u = 0 :=
    if_pos (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_Icc.mpr ⟨hu,hu'⟩)))))
  have ht : ∀ i ∈ I, Primes (P i) := fun i h r h' => (PrimeMask.mem.mp (hs (hi i h h'))).1
  have hx : (fun u => |D₀ u|) = (fun u => if u ∈ lost b k then 0 else |D' u|) := by
    funext u
    unfold D₀
    split <;> simp
  have hr := MarkTriangle.bound (p := p) (e := e) hN hR hw hz hl hl' hs hp hi hf he ha hg hd hL hh
  rw [hx] at hr
  refine le_trans (MarkDominate.bound hn hk hq ?_) hr
  intro u v
  have h0 := sub_nonneg.mpr (factor (z := u*v-1) ht).2
  simp only [term]
  rw [← sub_mul,← sub_mul,show G (u*v) - G (u*v) * Z I P (u*v-1) =
    G (u*v) * (1-Z I P (u*v-1)) by ring,abs_mul,abs_mul,abs_mul,abs_of_nonneg h0]

end BPSW.MarkStair

#check @BPSW.MarkStair.bound
#print axioms BPSW.MarkStair.bound
