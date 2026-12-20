import BPSW.ArcRow
import BPSW.ArcClip
import BPSW.ArcForm

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators Classical ComplexConjugate

namespace BPSW.ArcRowBound

theorem clip_norm {X : ℝ} (hX : 0 < X) (lam a b : ℝ) :
    ‖ArcClip.clip X lam a b‖ ≤ if |a-b| ≤ 3/X then 1 else 0 := by
  unfold ArcClip.clip ArcNode.K
  split
  · rename_i hi
    split
    · rename_i he
      have hExp : |Real.exp a - Real.exp b| ≤ 1/X := by
        apply (le_div_iff₀ hX).mpr
        rw [ArcClip.arg, abs_mul, abs_of_pos hX] at he
        simpa only [mul_comm] using he
      have hab : |a-b| ≤ 3/X := calc
        _ ≤ 3*|Real.exp a - Real.exp b| := ArcLipschitz.exp_lower hi.1.1 hi.2.1
        _ ≤ 3*(1/X) := mul_le_mul_of_nonneg_left hExp (by norm_num)
        _ = _ := by ring
      rw [if_pos hab, ArcSmooth.norm_e]
    · rw [norm_zero]
      split <;> norm_num
  · rw [norm_zero]
    split <;> norm_num

theorem bound {M : ℕ} [NeZero M] {P X : ℝ}
    (hP : 0 < P) (hX : 0 < X) (hPM : P*X ≤ (M:ℝ))
    (lam : ℝ) (g : ZMod M → ℂ) :
    ‖ArcForm.quad Finset.univ g (fun i j => ArcClip.clip X lam (ArcSmooth.pt P i) (ArcSmooth.pt P j))‖ ≤
      (7*(M:ℝ)/(P*X)) * ∑ i, ‖g i‖^2 := by
  let E : Finset (ZMod M) := Finset.univ
  let H (i j : ZMod M) := ArcClip.clip X lam (ArcSmooth.pt P i) (ArcSmooth.pt P j)
  let near (i j : ZMod M) : Prop := |ArcSmooth.pt P i - ArcSmooth.pt P j| ≤ 3/X
  let w (i j : ZMod M) : ℝ := if near i j then ‖g i‖^2 else 0
  let C := 7*(M:ℝ)/(P*X)
  have hsym (i j : ZMod M) : near i j ↔ near j i := by
    unfold near
    rw [abs_sub_comm (ArcSmooth.pt P i) (ArcSmooth.pt P j)]
  have hclip (i j : ZMod M) : ‖H i j‖ ≤ if near i j then 1 else 0 :=
    clip_norm hX lam (ArcSmooth.pt P i) (ArcSmooth.pt P j)
  have hpoint (i j : ZMod M) :
      ‖g i * conj (g j) * H i j‖ ≤ (1/2)*(w i j + w j i) := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    by_cases h : near i j
    · have h' := (hsym i j).mp h
      have hc : ‖H i j‖ ≤ 1 := by simpa only [if_pos h] using hclip i j
      simp only [w, if_pos h, if_pos h']
      calc
        _ ≤ (‖g i‖*‖g j‖)*1 :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ _ := by nlinarith only [sq_nonneg (‖g i‖ - ‖g j‖)]
    · have h' : ¬ near j i := fun hi => h ((hsym i j).mpr hi)
      have hc : ‖H i j‖ ≤ 0 := by simpa only [if_neg h] using hclip i j
      simp only [w, if_neg h, if_neg h', add_zero, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc
  have hrow (i : ZMod M) : (∑ j ∈ E, w i j) ≤ C*‖g i‖^2 := by
    unfold w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ArcRow.bound i hP hX hPM) (sq_nonneg _)
  have hsum : (∑ i ∈ E, ∑ j ∈ E, w i j) ≤ C*∑ i ∈ E, ‖g i‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hrow i
  have hswap : (∑ i ∈ E, ∑ j ∈ E, w j i) = ∑ i ∈ E, ∑ j ∈ E, w i j :=
    Finset.sum_comm
  change ‖ArcForm.quad E g H‖ ≤ C*∑ i ∈ E, ‖g i‖^2
  unfold ArcForm.quad
  calc
    _ ≤ ∑ i ∈ E, ∑ j ∈ E, (1/2)*(w i j + w j i) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpoint i j))
    _ = (1/2) * ((∑ i ∈ E, ∑ j ∈ E, w i j) + (∑ i ∈ E, ∑ j ∈ E, w j i)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ i ∈ E, ∑ j ∈ E, w i j := by rw [hswap]; ring
    _ ≤ _ := hsum

end BPSW.ArcRowBound

#check @BPSW.ArcRowBound.clip_norm
#check @BPSW.ArcRowBound.bound
#print axioms BPSW.ArcRowBound.clip_norm
#print axioms BPSW.ArcRowBound.bound
