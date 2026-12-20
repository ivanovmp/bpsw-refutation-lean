import BPSW.MinorSlices
import BPSW.MinorLongStrip

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPhysical


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative
open BPSW.MinorSlices BPSW.MinorCenter BPSW.MinorLongStrip

noncomputable def slope (d : Data) (x : ℕ × ℕ) (a : Site d) := tau a.2 ((x.2:ℝ)/x.1)
noncomputable def offset (d : Data) (x : ℕ × ℕ) (a : Site d) :=
  -(a.2.2:ℝ)/((U d:ℝ)*x.1)
noncomputable def lo (d : Data) (a : Site d) := (total a.1:ℝ)/H d
noncomputable def hi (d : Data) (a : Site d) := 2*(total a.1:ℝ)/H d
def gate (d : Data) (x : ℕ × ℕ) (a : Site d) :=
  1 < (x.1:ℝ)/d.V*slope d x a ∧ (x.1:ℝ)/d.V*slope d x a ≤ 2 ∧ testAt d a ((x.2:ℝ)/x.1)

variable {d : Data} {x : ℕ × ℕ} {u : ℕ} {a : Site d}

theorem big (hx : x ∈ rows d.V 1) : 2*res d ≤ x.1 := by
  have hh := threshold d
  have hl : 0 < 2^n d.b := by positivity
  have h := square d
  have hv := (at_row hx).1
  nlinarith only [hh,hl,h,hv]

theorem slope_bound (hx : x ∈ rows d.V 1) (h : 1 < (x.1:ℝ)/d.V*slope d x a) :
    1/2 ≤ slope d x a := by
  have hv := (limits d).2
  refine MinorCenter.lower (by positivity) ?_ h
  rw [div_le_iff₀ (by positivity : 0 < (d.V:ℝ))]
  exact_mod_cast (at_row hx).2.1

theorem offset_bound (hx : x ∈ rows d.V 1)
    (ha : a ∈ base d.I d.P (width d.b+1) (Z d)) :
    |offset d x a| ≤ 1/(res d:ℝ) := by
  obtain ⟨hu,hv⟩ := limits d
  have hs := hv.trans (at_row hx).1
  have hr := pos d
  have hz : |a.2.2| ≤ (Z d:ℤ) := abs_le.mpr
    (Finset.mem_Icc.mp (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2).2)
  have hb : |(a.2.2:ℝ)| ≤ res d := by
    exact_mod_cast hz.trans (by exact_mod_cast MinorRes.box d : (Z d:ℤ) ≤ res d)
  rw [offset,abs_div,abs_neg,abs_of_pos (by positivity : 0 < (U d:ℝ)*x.1),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← sq]
  exact_mod_cast (square d).trans ((at_row hx).1.le.trans (Nat.le_mul_of_pos_left _ hu))

theorem upper_eq (hx : x ∈ rows d.V 1) (hg : (u,x) ∈ roots (U d) d.V) (a : Site d) :
    (u:ℝ)/U d*slope d x a + offset d x a = ((act (u,x) a.2).1:ℝ)/U d := by
  obtain ⟨hu,hv⟩ := limits d
  have hs := hv.trans (at_row hx).1
  have hh : (u:ℝ)*x.2-(x.1:ℝ)*c (u,x) = 1 := by
    exact_mod_cast MinorRoot.det hu hv hg
  simp only [act,dot,slope,tau,offset,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  field_simp
  linear_combination (a.2.2:ℝ)*hh

theorem lower_eq (hx : x ∈ rows d.V 1) (u : ℕ) (a : Site d) :
    (x.1:ℝ)/d.V*slope d x a = ((act (u,x) a.2).2:ℝ)/d.V := by
  simp only [act,dot_eq _ (Nat.zero_lt_of_lt (at_row hx).1),slope]
  ring

end BPSW.MinorPhysical

#check @BPSW.MinorPhysical.big
#check @BPSW.MinorPhysical.slope_bound
#check @BPSW.MinorPhysical.offset_bound
#check @BPSW.MinorPhysical.upper_eq
#check @BPSW.MinorPhysical.lower_eq
#print axioms BPSW.MinorPhysical.big
#print axioms BPSW.MinorPhysical.slope_bound
#print axioms BPSW.MinorPhysical.offset_bound
#print axioms BPSW.MinorPhysical.upper_eq
#print axioms BPSW.MinorPhysical.lower_eq
