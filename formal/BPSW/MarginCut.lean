import BPSW.MarginInitial
import BPSW.MarginSieve

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginCut


open BPSW.SlotPrice BPSW.ShiftTriangle

def lost (b k : ℕ) : Finset ℕ :=
  Finset.Icc 1 (2^k) ∪ Finset.Ioc (2^(b/2-k)) (2^(b/2+k)) ∪
    Finset.Ioc (2^(b-k-1)) (2^b)

noncomputable def fee (a k : ℕ) := 200000 * ((a:ℝ)+1)^2 + 18*(4*(k:ℝ)+1)

variable {a k b : ℕ} {f : ℕ → ℝ}

theorem split (ha : a ≤ k) (hk : 2*k+2 ≤ b/2)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ y : ℕ, 2^a ≤ y → ∑ i ∈ Finset.Icc 1 y, f i ≤ 9 * y) :
    ∑ i ∈ lost b k, f i / i ≤
      (∑ i ∈ Finset.Icc 1 (2^a), f i / i) + 18*(4*(k:ℝ)+1) := by
  have add (l r : ℕ) (hl : a ≤ l) (hr : l ≤ r) :
      ∑ i ∈ Finset.Ioc (2^l) (2^r), f i / i ≤ 18 * ↑(r-l:ℕ) := by
    have hh := MarginDyad.interval (C := 9) hf hr (fun y hy =>
      h y ((Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans hy))
    norm_num at hh
    exact hh

  have hu (s t : Finset ℕ) :
      ∑ i ∈ s ∪ t, f i / i ≤ (∑ i ∈ s, f i / i) + ∑ i ∈ t, f i / i :=
    (le_add_of_nonneg_right (Finset.sum_nonneg (s := s ∩ t)
      fun i _ => div_nonneg (hf i) (Nat.cast_nonneg _))).trans_eq
        Finset.sum_union_inter
  have hs : Finset.Icc 1 (2^k:ℕ) = Finset.Icc 1 (2^a) ∪ Finset.Ioc (2^a) (2^k) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have hp : (0:ℕ) < 2^a := by positivity
    ext i
    simp only [Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc]
    omega
  rw [lost,hs]
  refine (hu _ _).trans ((add_le_add (hu _ _) (add _ _ (by omega) (by omega))).trans ?_)
  refine (add_le_add (add_le_add ((hu _ _).trans (add_le_add le_rfl (add a k le_rfl ha)))
    (add _ _ (by omega) (by omega))) le_rfl).trans ?_
  rw [show b/2+k-(b/2-k) = 2*k by omega,show b-(b-k-1) = k+1 by omega]
  have he : (↑(k-a:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
  push_cast
  linarith only [he]

theorem total (hw : 196 ≤ 2^a) (ha : 442*a ≤ k) (hk : 2*k+2 ≤ b/2) :
    ∑ i ∈ lost b k, |delta (2^a) (C (2^a)) i| / i ≤ fee a k := by
  have hp : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega,pow_zero] at hw
    omega
  have hh (y : ℕ) (hy : 2^(442*a) ≤ y) := MarginSieve.bound hw
    (show (2^a)^442 ≤ y by rw [← pow_mul,mul_comm a]; exact hy)
  exact (split ha hk (fun i => abs_nonneg _) hh).trans (add_le_add (MarginInitial.bound hp) le_rfl)

end BPSW.MarginCut

#check @BPSW.MarginCut.split
#check @BPSW.MarginCut.total
#print axioms BPSW.MarginCut.split
#print axioms BPSW.MarginCut.total
