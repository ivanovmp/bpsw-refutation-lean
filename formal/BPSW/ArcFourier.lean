import BPSW.ArcFejer
import BPSW.ArcNode
import Mathlib.Data.Int.Interval

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators

namespace BPSW.ArcFourier

private def diff (x : ℕ × ℕ) : ℤ := (x.1:ℤ)-(x.2:ℤ)

private def pairs (m : ℕ) : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m

private theorem card_fiber (m : ℕ) (k : ℤ) :
    ((pairs m).filter (fun x => diff x = k)).card = m-k.natAbs := by
  let F := (pairs m).filter (fun x => diff x = k)
  let A := max 0 (-k)
  let B := min (m:ℤ) ((m:ℤ)-k)
  have hmem (x : ℕ × ℕ) (hx : x ∈ F) : x.1 < m ∧ x.2 < m ∧ diff x = k := by
    obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hx'
    exact ⟨Finset.mem_range.mp h₁, Finset.mem_range.mp h₂, he⟩
  have hc : F.card = (Finset.Ico A B).card := by
    refine Finset.card_bij (fun x _ => (x.2:ℤ)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨h₁, h₂, he⟩ := hmem x hx
      unfold diff at he
      refine Finset.mem_Ico.mpr ⟨max_le_iff.mpr ⟨by omega, by omega⟩,
        lt_min_iff.mpr ⟨by omega, by omega⟩⟩
    · intro x hx y hy he
      have h₁ := (hmem x hx).2.2
      have h₂ := (hmem y hy).2.2
      unfold diff at h₁ h₂
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      obtain ⟨hyA, hyB⟩ := Finset.mem_Ico.mp hy
      have hy0 : 0 ≤ y := (le_max_left 0 (-k)).trans hyA
      have hyk : 0 ≤ y+k := by
        have hle := (le_max_right 0 (-k)).trans hyA
        omega
      have hym : y < (m:ℤ) := hyB.trans_le (min_le_left _ _)
      have hykm : y+k < (m:ℤ) := by
        have hlt := hyB.trans_le (min_le_right _ _)
        omega
      refine ⟨((y+k).toNat,y.toNat), Finset.mem_filter.mpr ⟨?_, ?_⟩, Int.toNat_of_nonneg hy0⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · change (↑((y+k).toNat):ℤ) - (↑(y.toNat):ℤ) = k
        rw [Int.toNat_of_nonneg hyk, Int.toNat_of_nonneg hy0]
        ring
  change F.card = _
  rw [hc, Int.card_Ico]
  change (min (m:ℤ) ((m:ℤ)-k) - max 0 (-k)).toNat = m-k.natAbs
  by_cases hk : 0 ≤ k
  · rw [min_eq_right (by omega : (m:ℤ)-k ≤ m), max_eq_left (by omega : -k ≤ 0)]
    have hk' : (k.natAbs:ℤ) = k := by rw [Int.natCast_natAbs, abs_of_nonneg hk]
    omega
  · rw [min_eq_left (by omega : (m:ℤ) ≤ (m:ℤ)-k), max_eq_right (by omega : 0 ≤ -k)]
    have hk' : (k.natAbs:ℤ) = -k := by rw [Int.natCast_natAbs, abs_of_nonpos (by omega)]
    omega

theorem expand (m : ℕ) (θ : ℝ) :
    (ArcFejer.L m θ : ℂ) =
      ∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ),
        (↑(((m:ℝ)-|(k:ℝ)|)/(m:ℝ)) : ℂ) * ArcNode.e (θ*(k:ℝ)) := by
  let A := Finset.Icc (-(m:ℤ)) (m:ℤ)
  let f (k : ℤ) := ArcNode.e (θ*(k:ℝ))
  have hmap (x : ℕ × ℕ) (hx : x ∈ pairs m) : diff x ∈ A := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hx
    have h₁' := Finset.mem_range.mp h₁
    have h₂' := Finset.mem_range.mp h₂
    exact Finset.mem_Icc.mpr ⟨by unfold diff; omega, by unfold diff; omega⟩
  have hsum : (∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*((j:ℂ)-(j':ℂ)))) =
      ∑ x ∈ pairs m, f (diff x) := by
    rw [pairs, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    simp only [f, diff, ArcNode.e, Complex.ofReal_mul, Int.cast_sub, Int.cast_natCast,
      Complex.ofReal_sub, Complex.ofReal_natCast]
    congr 1
    ring
  rw [ArcFejer.expand, hsum, ← Finset.sum_fiberwise_of_maps_to' hmap f, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkAbs : |k| ≤ (m:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
  have hkNat : k.natAbs ≤ m := Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hkAbs)
  have hCard : (((pairs m).filter (fun x => diff x = k)).card : ℝ) = (m:ℝ)-|(k:ℝ)| := calc
    _ = (m:ℝ)-(k.natAbs:ℝ) := by rw [card_fiber, Nat.cast_sub hkNat]
    _ = _ := by rw [← Int.cast_natCast k.natAbs, Int.natCast_natAbs, Int.cast_abs]
  rw [Finset.sum_const, nsmul_eq_mul,
    ← Complex.ofReal_natCast ((pairs m).filter (fun x => diff x = k)).card, hCard, Complex.ofReal_div,
    Complex.ofReal_natCast]
  change (↑((m:ℝ)-|(k:ℝ)|) * f k) / (m:ℂ) = _ / (m:ℂ) * f k
  ring

end BPSW.ArcFourier

#check @BPSW.ArcFourier.expand
#print axioms BPSW.ArcFourier.expand
