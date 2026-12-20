import BPSW.MinorMesh
import BPSW.MinorPeriodic
import Mathlib.Data.Finset.Max

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorMeshWeight

theorem average_bounds (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) :
    0 ≤ (∑ i : Fin m, f i.val)/(m:ℝ) ∧
      (∑ i : Fin m, f i.val)/(m:ℝ) ≤ 1/(m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [Fin.sum_univ_eq_sum_range]
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => (hf i).1)) hm'.le, ?_⟩
  apply (div_le_iff₀ hm').2
  calc
    _ ≤ ∑ _ ∈ Finset.range m, (1:ℝ)/(m:ℝ) :=
      Finset.sum_le_sum (fun i _ => (hf i).2)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- The weighted mesh mass differs from the interval length, scaled by the
mesh density and the period average, by at most four. -/
theorem bound (a b x y : ℝ) (hx : 0 < x) (F : ℝ → Prop)
    (hF : ∀ z, F z → a ≤ z ∧ z ≤ b)
    (h : ∀ z, a < z → z < b → F z)
    (hinterval : ∀ u v w, u ≤ v → v ≤ w → F u → F w → F v)
    (S : Finset ℕ) (hS : ∀ i : ℕ, F (((i:ℝ)+y)/x) → i ∈ S)
    (hleft : -1 ≤ x*a-y)
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ S.filter (fun i : ℕ => F (((i:ℝ)+y)/x)), f i) -
      x*max (b-a) 0*((∑ i : Fin m, f i.val)/(m:ℝ))| ≤ 4 := by
  let z (i : ℕ) := ((i:ℝ)+y)/x
  let U := S.filter (fun i => F (z i))
  let avg := (∑ i : Fin m, f i.val)/(m:ℝ)
  have hmono : Monotone z := by
    intro i j hij
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (add_le_add_left hij' y) hx.le
  have hperiod : |(∑ i ∈ U, f i) - (U.card:ℝ)*avg| ≤ 2 := by
    by_cases hU : U.Nonempty
    · let l := U.min' hU
      let r := U.max' hU
      have hl : l ∈ U := Finset.min'_mem U hU
      have hr : r ∈ U := Finset.max'_mem U hU
      have hlr : l ≤ r+1 := (Finset.min'_le U r hr).trans (Nat.le_succ r)
      have hEq : U = Finset.Ico l (r+1) := by
        ext i
        constructor
        · intro hi
          exact Finset.mem_Ico.mpr ⟨Finset.min'_le U i hi,
            Nat.lt_succ_of_le (Finset.le_max' U i hi)⟩
        · intro hi
          obtain ⟨hli, hir⟩ := Finset.mem_Ico.mp hi
          have hh : F (z i) :=
            hinterval _ _ _ (hmono hli) (hmono (Nat.le_of_lt_succ hir))
              (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2
          exact Finset.mem_filter.mpr ⟨hS i hh, hh⟩
      rw [hEq, Nat.card_Ico, Nat.cast_sub hlr]
      exact MinorPeriodic.bound f m hm hf hp l (r+1) hlr
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU]
  have hmesh : |(U.card:ℝ) - x*max (b-a) 0| ≤ 2 :=
    MinorMesh.bound a b x y hx F hF h S hS hleft
  have havg := average_bounds f m hm hf
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have havg' : avg ≤ 1 := havg.2.trans
    ((div_le_iff₀ (by linarith only [hm'] : 0 < (m:ℝ))).mpr (by simpa only [one_mul] using hm'))
  have hscaled : |(U.card:ℝ)*avg - x*max (b-a) 0*avg| ≤ 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg havg.1]
    exact (mul_le_mul_of_nonneg_right hmesh havg.1).trans (by linarith only [havg'])
  change |(∑ i ∈ U, f i) - x*max (b-a) 0*avg| ≤ 4
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hperiod
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hscaled
  exact abs_le.mpr ⟨by linarith only [hp₁, hs₁], by linarith only [hp₂, hs₂]⟩

end BPSW.MinorMeshWeight

#check @BPSW.MinorMeshWeight.average_bounds
#check @BPSW.MinorMeshWeight.bound
#print axioms BPSW.MinorMeshWeight.average_bounds
#print axioms BPSW.MinorMeshWeight.bound
