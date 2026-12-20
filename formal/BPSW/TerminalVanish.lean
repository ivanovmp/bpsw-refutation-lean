import BPSW.SlotValue
import BPSW.TerminalTheta

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.TerminalVanish

private theorem axis_zero {R : ℕ} (p : ℕ) (hR : 0 < R) {x : ℝ} (hx : x ≤ 1/(R:ℝ)) :
    SlotWeight.axis p R x = 0 := by
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have he : (R:ℝ)*x ≤ (↑(4*p+1:ℕ):ℝ) := calc
    _ ≤ (R:ℝ)*(1/(R:ℝ)) := mul_le_mul_of_nonneg_left hx hR'.le
    _ = 1 := mul_div_cancel₀ _ hR'.ne'
    _ ≤ _ := by exact_mod_cast (show 1 ≤ 4*p+1 by omega)
  have hc : MassRamp.cut p R x = 0 := by
    unfold MassRamp.cut
    rw [max_eq_left (by linarith only [he]), min_eq_right zero_le_one]
  rw [SlotWeight.axis, hc, zero_div]

theorem vanish {p R m j : ℕ} {l : List ℕ} (hRj : R ≤ j) (hm : 1 < m) (hR : 0 < R)
    (hl : l ∈ SlotRows.rows m j) : SlotValue.tests p R m j l = 0 := by
  have hj : 0 < j := hR.trans_le hRj
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hindex : ∃ i < j, TerminalTheta.θ i m l ≤ 1/(R:ℝ) := by
    by_contra! h
    have hs : (∑ _i ∈ Finset.range j, 1/(R:ℝ)) < ∑ i ∈ Finset.range j, TerminalTheta.θ i m l :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hj⟩
        (fun i hi => h i (Finset.mem_range.mp hi))
    rw [TerminalTheta.total hm hl, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
      mul_one_div] at hs
    have hle : (1:ℝ) ≤ (j:ℝ)/(R:ℝ) := (le_div_iff₀ hR').mpr (by
      simpa only [one_mul] using (Nat.cast_le.mpr hRj : (R:ℝ) ≤ j))
    exact (not_lt_of_ge hle) hs
  obtain ⟨i, hi, hθ⟩ := hindex
  have hlen := ((SlotRows.mem (by omega : 0 < m)).mp hl).1
  have hip : i < l.length := hi.trans_eq hlen.symm
  have hq : SlotIndex.entry i l ∈ l := by
    rw [SlotIndex.entry, List.getElem?_eq_getElem hip, Option.getD_some]
    exact List.getElem_mem hip
  have hz : (l.map (fun (q : ℕ) => SlotWeight.axis p R (Real.log q / Real.log m))).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨SlotIndex.entry i l, hq, axis_zero p hR hθ⟩)
  rw [SlotValue.tests, SlotWeight.g, hz, zero_div]

end BPSW.TerminalVanish

#check @BPSW.TerminalVanish.vanish
#print axioms BPSW.TerminalVanish.vanish
