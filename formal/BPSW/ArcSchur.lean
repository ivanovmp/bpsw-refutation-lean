import BPSW.ArcSplit

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcSchur


open BPSW.ArcGate BPSW.ArcSplit

variable {G : ℕ} [NeZero G] {Y a b : ℕ} {R : ℝ} {J : Finset ℕ}

theorem bound (U : Finset (ZMod G)) (f : ℕ → ℝ)
    (hr : ∀ l ∈ J, (∑ r ∈ J, if |t a b (1+l) (1+r)| ≤ (Y:ℤ) then f l ^ 2 else 0) ≤ 3 * f l ^ 2)
    (hc : ∀ r ∈ J, (∑ l ∈ J, if |t a b (1+l) (1+r)| ≤ (Y:ℤ) then f r ^ 2 else 0) ≤ 3 * f r ^ 2)
    (hf : ∑ l ∈ J, (f l)^2 ≤ R) :
    ‖∑ l ∈ J, ∑ r ∈ J, entry U Y a b (1+l) (1+r) * (↑(f l) * ↑(f r))‖ ≤
      3 * ((U.card : ℝ) / G) * R := by
  let c := (U.card : ℝ) / G
  have hc' : 0 ≤ c := by unfold c; positivity
  let A (l r : ℕ) := if |t a b (1+l) (1+r)| ≤ (Y:ℤ) then f l ^ 2 else 0
  let B (l r : ℕ) := if |t a b (1+l) (1+r)| ≤ (Y:ℤ) then f r ^ 2 else 0
  have hh (l r : ℕ) : ‖entry U Y a b (1+l) (1+r) * (↑(f l) * ↑(f r))‖ ≤
      (c/2)*(A l r + B l r) := by
    by_cases h : |t a b (1+l) (1+r)| ≤ (Y:ℤ)
    · rw [norm_mul,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
      have h' : |f l * f r| ≤ ((f l)^2+(f r)^2)/2 :=
        abs_le.mpr ⟨by linarith only [sq_nonneg (f l+f r)],by linarith only [sq_nonneg (f l-f r)]⟩
      refine (mul_le_mul (norm_entry _ _ _ _ _ _) h' (abs_nonneg _) hc').trans_eq ?_
      simp only [A,B,if_pos h,c]
      ring
    simp [entry,A,B,h]
  have ha : (∑ l ∈ J, ∑ r ∈ J, A l r) ≤ 3 * R := by
    refine (Finset.sum_le_sum hr).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hf (by norm_num)
  have hb : (∑ l ∈ J, ∑ r ∈ J, B l r) ≤ 3 * R := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hc).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hf (by norm_num)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => hh l r)).trans ?_)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0 ≤ c/2)).trans_eq
    (by unfold c; ring)

end BPSW.ArcSchur

#check @BPSW.ArcSchur.bound
#print axioms BPSW.ArcSchur.bound
