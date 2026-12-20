import BPSW.MinorScaledRows

set_option Elab.async false

open scoped BigOperators

namespace BPSW.MinorRowSum

open MinorScaledRows (rows rows_sum denoms)

/-- Sum the pointwise progression and strip errors over the lower rows. -/
theorem bound {V U R : ℕ} (hV : 0 < V) (hU : 0 < U) (hR : 0 < R) (h : R*V ≤ U)
    {C : ℝ} (hC : 0 ≤ C) (f g : ℕ × ℕ → ℝ)
    (hfg : ∀ x ∈ rows V 1, |f x-(U:ℝ)*V*g x| ≤ 4+C*((U:ℝ)/x.1/R)) :
    |(∑ x ∈ rows V 1, f x) - (U:ℝ)*V*(∑ x ∈ rows V 1, g x)| ≤
      (U:ℝ)*V*((8+C)/R) := by
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hnorm : (V:ℝ) ≤ (U:ℝ)/R := (le_div_iff₀ hR').mpr (by
    rw [mul_comm (V:ℝ)]
    exact_mod_cast h)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ rows V 1, |f x-(U:ℝ)*V*g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ rows V 1, (4+C*((U:ℝ)/x.1/R)) := Finset.sum_le_sum hfg
    _ = ∑ s ∈ Finset.Ioc V (2*V), ∑ _ ∈ Finset.Ico 1 s, (4+C*((U:ℝ)/s/R)) := by
      rw [rows_sum]
      simp only [denoms, Nat.div_one]
    _ ≤ ∑ _ ∈ Finset.Ioc V (2*V), (8*(V:ℝ)+C*((U:ℝ)/R)) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hVs, hsV⟩ := Finset.mem_Ioc.mp hs
      have hs' : 0 < (s:ℝ) := by exact_mod_cast hV.trans hVs
      have hsV' : (s:ℝ) ≤ 2*(V:ℝ) := by exact_mod_cast hsV
      have hcost : 0 ≤ 4+C*((U:ℝ)/s/R) :=
        add_nonneg (by norm_num) (mul_nonneg hC (div_nonneg (div_nonneg hU'.le hs'.le) hR'.le))
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      calc
        _ ≤ (s:ℝ)*(4+C*((U:ℝ)/s/R)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le s 1) hcost
        _ = (s:ℝ)*4+C*(((U:ℝ)/s)*s/R) := by ring
        _ = 4*(s:ℝ)+C*((U:ℝ)/R) := by rw [div_mul_cancel₀ _ hs'.ne', mul_comm (s:ℝ) 4]
        _ ≤ _ := by linarith only [hsV']
    _ = (V:ℝ)*(8*(V:ℝ)+C*((U:ℝ)/R)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*V-V = V by omega]
    _ ≤ (V:ℝ)*(8*((U:ℝ)/R)+C*((U:ℝ)/R)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnorm]) (Nat.cast_nonneg V)
    _ = _ := by ring

end BPSW.MinorRowSum

#check @BPSW.MinorRowSum.bound
#print axioms BPSW.MinorRowSum.bound
