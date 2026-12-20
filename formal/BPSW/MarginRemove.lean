import BPSW.MarginBeta

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginRemove


open BPSW.SlotReplace BPSW.ShiftTriangle

variable {N : ℕ} {G D B : Weight} {A K : ℝ}

theorem estimate (hN : 0 < N) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hb : ∀ y : ℕ, 1 ≤ y → y ≤ 2*N → ∑ v ∈ Finset.Icc 1 y, |B v| ≤ K*y)
    (D : Weight) (S : Finset ℕ) :
    |tri N G D (fun _ => B) - tri N G (fun u => if u ∈ S then 0 else D u) (fun _ => B)| ≤
      2*A*K * ∑ u ∈ S, |D u| / u := by
  let F (u v : ℕ) := if N < u*v then G (u*v) * D u * B v else 0
  let L := A*K*(↑(2*N:ℕ):ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  have he : tri N G D (fun _ => B) - tri N G (fun u => if u ∈ S then 0 else D u) (fun _ => B) =
      (1/(N:ℝ)) * ∑ u ∈ (Finset.Icc 1 (2*N)).filter (· ∈ S), ∑ v ∈ Finset.Icc 1 (2*N/u), F u v := by
    rw [tri,tri,← mul_sub,← Finset.sum_sub_distrib,Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : u ∈ S <;> simp [h,F]

  have hrow (u : ℕ) (hu : u ∈ Finset.Icc 1 (2*N)) :
      |∑ v ∈ Finset.Icc 1 (2*N/u), F u v| ≤ L*(|D u| / u) := by
    obtain ⟨hl',hu'⟩ := Finset.mem_Icc.mp hu
    have hy : 1 ≤ 2*N/u := (Nat.le_div_iff_mul_le hl').mpr (by simpa using hu')
    have hq : (↑(2*N/u:ℕ):ℝ) ≤ (↑(2*N:ℕ):ℝ)/u := Nat.cast_div_le
    calc
      _ ≤ ∑ v ∈ Finset.Icc 1 (2*N/u), |F u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Finset.Icc 1 (2*N/u), A * |D u| * |B v| := by
        refine Finset.sum_le_sum fun v hv => ?_
        have h := (Nat.le_div_iff_mul_le hl').mp (Finset.mem_Icc.mp hv).2
        unfold F
        split
        · next h0 =>
          rw [abs_mul,abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hg _ (Finset.mem_Ioc.mpr ⟨h0,(mul_comm _ _).le.trans h⟩))
              (abs_nonneg _)) (abs_nonneg _)
        · rw [abs_zero]; positivity
      _ ≤ A * |D u| * (K * ((↑(2*N:ℕ):ℝ)/u)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((hb _ hy (Nat.div_le_self _ _)).trans
          (mul_le_mul_of_nonneg_left hq hk)) (by positivity)
      _ = _ := by unfold L; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := (Finset.Icc 1 (2*N)).filter (· ∈ S)) (fun u hu => hrow u (Finset.mem_filter.mp hu).1))
  rw [← Finset.mul_sum] at hh
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.Icc 1 (2*N)).filter (· ∈ S))
    (t := S) (f := fun u => |D u| / u) (fun u h => (Finset.mem_filter.mp h).2)
    (fun _ _ _ => by positivity)
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ht hl))
    (by positivity : 0 ≤ 1/(N:ℝ))).trans_eq ?_
  unfold L
  push_cast
  field_simp

end BPSW.MarginRemove

#check @BPSW.MarginRemove.estimate
#print axioms BPSW.MarginRemove.estimate
