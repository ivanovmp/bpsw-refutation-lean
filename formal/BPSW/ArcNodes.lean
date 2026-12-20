import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.ArcNodes

def width (G Z Y : ℕ) : ℕ :=
  2*G*Z/Y

def centers (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ Finset.range Q).filter (fun z => z.2 < z.1 ∧ z.2.Coprime z.1)

def offsets (R : ℕ) : Finset ℤ :=
  Finset.Icc (-(R:ℤ)) (R:ℤ)

def major (Q Z Y G : ℕ) : Finset (ZMod G) :=
  (centers Q ×ˢ offsets (width G Z Y)).image
    (fun z => (↑(G/z.1.1*z.1.2:ℕ) : ZMod G) + (z.2 : ZMod G))

theorem mem_major {Q Z Y G : ℕ} {j : ZMod G} :
    j ∈ major Q Z Y G ↔
      ∃ (q c : ℕ) (r : ℤ), 1 ≤ q ∧ q ≤ Q ∧ c < q ∧ c.Coprime q ∧
        |r| ≤ (width G Z Y : ℤ) ∧ j = (↑(G/q*c:ℕ) : ZMod G) + (r : ZMod G) := by
  constructor
  · intro hj
    obtain ⟨⟨⟨q, c⟩, r⟩, hs, he⟩ := Finset.mem_image.mp hj
    obtain ⟨hc, hr⟩ := Finset.mem_product.mp hs
    obtain ⟨hqc, hlt, hcop⟩ := Finset.mem_filter.mp hc
    obtain ⟨hq, _⟩ := Finset.mem_product.mp hqc
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    exact ⟨q, c, r, hq1, hqQ, hlt, hcop, abs_le.mpr (Finset.mem_Icc.mp hr), he.symm⟩
  · rintro ⟨q, c, r, hq1, hqQ, hlt, hcop, hr, he⟩
    refine Finset.mem_image.mpr ⟨((q,c),r), Finset.mem_product.mpr ⟨?_, ?_⟩, he.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq1,hqQ⟩, Finset.mem_range.mpr (hlt.trans_le hqQ)⟩, hlt, hcop⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp hr)

private theorem card_centers (Q : ℕ) : (centers Q).card ≤ Q^2 := by
  unfold centers
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_range, pow_two]

private theorem card_offsets (R : ℕ) : (offsets R).card = 2*R+1 := by
  rw [offsets, Int.card_Icc]
  omega

theorem card_bound (Q Z Y G : ℕ) : (major Q Z Y G).card ≤ Q^2*(2*width G Z Y+1) := by
  unfold major
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, card_offsets]
  exact Nat.mul_le_mul_right _ (card_centers Q)

theorem bound {G Q Z Y : ℕ} (hY : 0 < Y) (_hQ : 1 ≤ Q) (hZ : 1 ≤ Z) (hYG : Y ≤ G) :
    ((major Q Z Y G).card : ℝ) / (G:ℝ) ≤ 5*(Q:ℝ)^2*(Z:ℝ)/(Y:ℝ) := by
  let R := width G Z Y
  have hc : ((major Q Z Y G).card : ℝ) ≤ (Q:ℝ)^2*(2*(R:ℝ)+1) := by
    exact_mod_cast card_bound Q Z Y G
  have hR : (R:ℝ)*(Y:ℝ) ≤ 2*(G:ℝ)*(Z:ℝ) := by
    exact_mod_cast (show R*Y ≤ 2*G*Z from Nat.div_mul_le_self (2*G*Z) Y)
  have hYZ : (Y:ℝ) ≤ (G:ℝ)*(Z:ℝ) := by
    exact_mod_cast (hYG.trans (Nat.le_mul_of_pos_right G hZ))
  have hWidth : (2*(R:ℝ)+1)*(Y:ℝ) ≤ 5*(G:ℝ)*(Z:ℝ) := by
    nlinarith only [hR, hYZ]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (hY.trans_le hYG)) (Nat.cast_pos.mpr hY)).mpr
  calc
    _ ≤ ((Q:ℝ)^2*(2*(R:ℝ)+1))*(Y:ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = (Q:ℝ)^2*((2*(R:ℝ)+1)*(Y:ℝ)) := by ring
    _ ≤ (Q:ℝ)^2*(5*(G:ℝ)*(Z:ℝ)) := mul_le_mul_of_nonneg_left hWidth (sq_nonneg _)
    _ = _ := by ring

end BPSW.ArcNodes

#check @BPSW.ArcNodes.mem_major
#check @BPSW.ArcNodes.card_bound
#check @BPSW.ArcNodes.bound
#print axioms BPSW.ArcNodes.mem_major
#print axioms BPSW.ArcNodes.card_bound
#print axioms BPSW.ArcNodes.bound
