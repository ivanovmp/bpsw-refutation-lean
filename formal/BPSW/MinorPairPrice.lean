import BPSW.MinorDifference
import Mathlib.Analysis.Real.Sqrt

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPairPrice


open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

variable {ι : Type} (E : Finset ι) (k : ι → ℝ) (f g : ι → World P → ℂ)
noncomputable def weight := ∑ e ∈ E, k e * sqNorm (f e)
noncomputable def fee := ∑ e ∈ E, k e * ‖pair (f e) (g e)‖

theorem nonneg (hk : ∀ e ∈ E, 0 ≤ k e) : 0 ≤ weight E k f :=
  Finset.sum_nonneg fun e he => mul_nonneg (hk e he) (MinorDifference.squared _)

theorem cs (hk : ∀ e ∈ E, 0 ≤ k e) : fee E k f g ^ 2 ≤ weight E k f * weight E k g := by
  let X (e) := Real.sqrt (k e * sqNorm (f e))
  let Y (e) := Real.sqrt (k e * sqNorm (g e))
  have hl : fee E k f g ≤ ∑ e ∈ E, X e * Y e := by
    refine Finset.sum_le_sum fun e he => ?_
    unfold X Y
    rw [← Real.sqrt_mul (mul_nonneg (hk e he) (MinorDifference.squared _))]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,mul_mul_mul_comm (k e) _ (k e),← sq]
    exact mul_le_mul_of_nonneg_left (MinorDifference.cs _ _) (sq_nonneg _)
  have hpos : 0 ≤ fee E k f g :=
    Finset.sum_nonneg fun e he => mul_nonneg (hk e he) (norm_nonneg _)
  refine (pow_le_pow_left₀ hpos hl 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq E X Y).trans_eq ?_)
  exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun e he =>
    Real.sq_sqrt (mul_nonneg (hk e he) (MinorDifference.squared _)))
    (Finset.sum_congr rfl fun e he => Real.sq_sqrt (mul_nonneg (hk e he) (MinorDifference.squared _)))

variable {b u v F G : ℝ}

theorem left (hk : ∀ e ∈ E, 0 ≤ k e) (hf : weight E k f * (u*v) ≤ F)
    (hg : weight E k g ≤ G*v) (hu : 0 ≤ u) (hv : 0 < v) :
    fee E k f g ^ 2 * u ≤ F*G := by
  have hG : 0 ≤ G := nonneg_of_mul_nonneg_left ((nonneg E k g hk).trans hg) hv
  refine ((mul_le_mul_of_nonneg_right (cs E k f g hk) hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (nonneg E k f hk)) hu)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hf hG)

theorem right (hk : ∀ e ∈ E, 0 ≤ k e) (hf : weight E k f ≤ F*v)
    (hg : weight E k g * (u*v) ≤ G) (hu : 0 ≤ u) (hv : 0 < v) :
    fee E k f g ^ 2 * u ≤ F*G := by
  have hF : 0 ≤ F := nonneg_of_mul_nonneg_left ((nonneg E k f hk).trans hf) hv
  refine ((mul_le_mul_of_nonneg_right (cs E k f g hk) hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (nonneg E k g hk)) hu)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hg hF)

theorem tri {a c u v : ℝ} (hu : 0 ≤ u) (ha : a^2*u ≤ v) (hb : b^2*u ≤ v)
    (hc : c^2*u ≤ v) : (a+b+c)^2*u ≤ 9*v := by
  have hh : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  linarith only [mul_le_mul_of_nonneg_right hh hu,ha,hb,hc]

end BPSW.MinorPairPrice

#check @BPSW.MinorPairPrice.nonneg
#check @BPSW.MinorPairPrice.cs
#check @BPSW.MinorPairPrice.left
#check @BPSW.MinorPairPrice.right
#check @BPSW.MinorPairPrice.tri
#print axioms BPSW.MinorPairPrice.nonneg
#print axioms BPSW.MinorPairPrice.cs
#print axioms BPSW.MinorPairPrice.left
#print axioms BPSW.MinorPairPrice.right
#print axioms BPSW.MinorPairPrice.tri
