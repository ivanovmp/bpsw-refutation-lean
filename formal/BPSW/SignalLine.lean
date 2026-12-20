import BPSW.ArcSmooth
import BPSW.ArcSin

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators

namespace BPSW.SignalLine

theorem weighted {θ : ℝ} (hθ : |θ| ≤ 1/2) (m : ℕ) :
    2*|θ| * ‖∑ k ∈ ArcGrid.freq m, ArcNode.e (θ*(k:ℝ))‖ ≤ 1 := by
  have hindex : (∑ k ∈ ArcGrid.freq m, ArcNode.e (θ*(k:ℝ))) =
      ∑ j ∈ Finset.range (2*m+1), ArcNode.e (θ*((j:ℝ)-(m:ℝ))) := by
    symm
    refine Finset.sum_bij (fun j _ => (j:ℤ)-(m:ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hej
      omega
    · intro k hk
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
      have hn : 0 ≤ k+(m:ℤ) := by omega
      refine ⟨(k+(m:ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · rw [Int.toNat_of_nonneg hn]
        omega
    · intro j _
      simp only [Int.cast_sub, Int.cast_natCast]
  have hphase (j : ℕ) :
      ArcNode.e (θ*((j:ℝ)-(m:ℝ))) =
        ArcNode.e (-(θ*(m:ℝ))) *
          Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ)) := by
    rw [show θ*((j:ℝ)-(m:ℝ)) = -(θ*(m:ℝ)) + θ*(j:ℝ) by ring, ArcSmooth.e_add]
    simp only [ArcNode.e, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [hindex]
  simp_rw [hphase]
  rw [← Finset.mul_sum, norm_mul, ArcSmooth.norm_e, one_mul]
  exact ArcSin.weighted hθ (2*m+1)

end BPSW.SignalLine

#check @BPSW.SignalLine.weighted
#print axioms BPSW.SignalLine.weighted