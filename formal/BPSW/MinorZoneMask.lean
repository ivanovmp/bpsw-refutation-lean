import BPSW.MinorPhysical

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorZoneMask


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative
open BPSW.MinorSlices BPSW.MinorCenter BPSW.MinorLongStrip

open BPSW.MinorPhysical

variable {d : Data} {x : ℕ × ℕ} {u : ℕ} {W : Finset (Site d)}

theorem unshifted (d : Data) (x : ℕ × ℕ) (W : Finset (Site d)) (t : ℝ) :
    mask W (slope d x) (fun _ => 0) (lo d) (hi d) (gate d x) t ↔
      allTests d W t ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1) := by
  have hh : 0 < (H d:ℝ) := by unfold H; positivity
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  simp only [add_zero,lo,hi,div_lt_iff₀ hh,le_div_iff₀ hh,
    gate,MinorPhysical.slope,spatial]
  rw [mul_comm (t*tau _ _) (H d:ℝ)]
  tauto

private theorem normalized (d : Data) (w v : ℤ) (a : Site d) :
    (1 ≤ (w:ℝ)/U d ∧ (w:ℝ)/U d ≤ 16 ∧ lo d a < (w:ℝ)/U d ∧ (w:ℝ)/U d ≤ hi d a ∧
      1 < (v:ℝ)/d.V ∧ (v:ℝ)/d.V ≤ 2) ↔
    ((U d:ℤ) ≤ w ∧ w ≤ ↑(16*U d:ℕ) ∧ ↑(total a.1*d.L:ℕ) < w ∧
      w ≤ ↑(total a.1*(2*d.L):ℕ) ∧ (d.V:ℤ) < v ∧ v ≤ ↑(2*d.V:ℕ)) := by
  obtain ⟨hu,hv⟩ := limits d
  have hU : 0 < (U d:ℝ) := by positivity
  have hV : 0 < (d.V:ℝ) := by positivity
  have hh : 0 < (H d:ℝ) := by unfold H; positivity
  have hL : 0 < d.L := by
    by_contra! h
    rw [U,show d.L = 0 by omega,mul_zero] at hu
    omega
  have he : (U d:ℝ) = (H d:ℝ)*d.L := Nat.cast_mul _ _
  have e1 : lo d a = (total a.1:ℝ)*d.L/U d := by rw [lo,he]; field_simp
  have e2 : hi d a = (total a.1:ℝ)*(2*d.L)/U d := by rw [hi,he]; field_simp
  rw [e1,e2,le_div_iff₀ hU,one_mul,div_le_iff₀ hU,div_lt_div_iff_of_pos_right hU,
    div_le_div_iff_of_pos_right hU,lt_div_iff₀ hV,one_mul,div_le_iff₀ hV]
  norm_cast

theorem shifted (hx : x ∈ rows d.V 1) (hg : (u,x) ∈ roots (U d) d.V)
    (hc : x.1.Coprime x.2) (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) :
    mask W (slope d x) (offset d x) (lo d) (hi d) (gate d x) ((u:ℝ)/U d) ↔
    ∀ a ∈ W, zone d (u,x) a := by
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have he := upper_eq hx hg a
  have hf := lower_eq hx u a
  have ht (h : 1 < ((act (u,x) a.2).2:ℝ)/d.V) :=
    MinorCenter.check (d:=d) (a:=a) (Finset.mem_filter.mp (hw ha)).2.2 hc
      (at_row hx).2.2.2.le (big hx) (slope_bound hx (a:=a) (hf.symm ▸ h))
  simp only [he,gate,hf,zone]
  have heq := normalized d (act (u,x) a.2).1 (act (u,x) a.2).2 a
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := heq.mp ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨a1,a2,a5,a6,a3,a4,(ht h5).mpr h7⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := heq.mpr ⟨h1,h2,h5,h6,h3,h4⟩
    exact ⟨a1,a2,a3,a4,a5,a6,(ht a5).mp h7⟩

end BPSW.MinorZoneMask

#check @BPSW.MinorZoneMask.unshifted
#check @BPSW.MinorZoneMask.shifted
#print axioms BPSW.MinorZoneMask.unshifted
#print axioms BPSW.MinorZoneMask.shifted
