import BPSW.SieveConvolution
import BPSW.SieveDivisor

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SieveVaughan BPSW.SieveBilinear BPSW.SievePrimitive
open BPSW.SieveConvolution BPSW.SieveBands

namespace BPSW.SieveTypeTwo

variable {a b k Y U : ℕ}

private theorem first_energy (U Y : ℕ) :
    energy U Y (coeff (longMu U)) ≤ (1 + Real.log Y)^4 := by
  have hs : Finset.Ioc U Y ⊆ Finset.Ioc 0 Y :=
    fun m hm => Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1,
      (Finset.mem_Ioc.mp hm).2⟩
  refine le_trans ?_ (SieveDivisor.bound Y)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [coeff,Complex.norm_real,Real.norm_eq_abs]
  exact longMu_bound _ _

theorem upper {n : ℕ} (hn : 0 < n) (hy : n ≤ Y) : Real.log n ≤ 1 + Real.log Y :=
  (Real.log_le_log (by positivity) (Nat.cast_le.mpr hy)).trans
    (le_add_of_nonneg_left zero_le_one)

private theorem second_energy (U Y : ℕ) :
    energy U Y (coeff (longLambda U)) ≤ (1 + Real.log Y)^3 := by
  let L := 1 + Real.log Y
  calc
    _ ≤ ∑ n ∈ Finset.Ioc U Y, (n:ℝ)⁻¹ * L^2 := by
      refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [coeff,Complex.norm_real,Real.norm_eq_abs]
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
      exact (longLambda_bound _ _).trans (upper (by omega) hu)
    _ = (∑ n ∈ Finset.Ioc U Y, (n:ℝ)⁻¹) * L^2 := (Finset.sum_mul ..).symm
    _ ≤ L*L^2 := mul_le_mul_of_nonneg_right (SieveBilinear.harmonic U Y) (sq_nonneg _)
    _ = _ := by unfold L; ring

noncomputable def cost (k U Y F : ℕ) :=
  ((k:ℝ)+1) * (H U Y F * ((1+Real.log Y)^4 + (1+Real.log Y)^3))

theorem bound (hU : 0 < U) (hY : 0 < Y) (hk : Y ≤ 2^k)
    (D F : ℕ) (except : Packet → Prop) (hab : a ≤ b) (hb : b ≤ Y) :
    (∑ i ∈ packets D F except, ‖raw (longMu U * longLambda U) a b i‖) ≤ cost k U Y F := by
  simp_rw [SieveConvolution.long _ hb]
  refine (SieveBilinear.bound hU hY hk D F except _ _ hab).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (first_energy U Y) (second_energy U Y)) (pos U F hY).le) (by positivity)

end BPSW.SieveTypeTwo

#check @BPSW.SieveTypeTwo.upper
#check @BPSW.SieveTypeTwo.bound
#print axioms BPSW.SieveTypeTwo.upper
#print axioms BPSW.SieveTypeTwo.bound
