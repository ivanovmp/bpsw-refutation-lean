import BPSW.MinorMeshWeight
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorMeshCompare

/-- Compare the weighted count on a mesh with the count on a second mesh
sampling the same closed interval. -/
theorem bound (U V : Finset ℕ) (x y r t : ℝ) (hx : 0 < x) (hr : 0 < r)
    (hmesh : ∃ a b : ℝ, -1 ≤ x*a-y ∧ -1 ≤ r*a-t ∧
      (∀ i : ℕ, i ∈ U ↔ a ≤ ((i:ℝ)+y)/x ∧ ((i:ℝ)+y)/x ≤ b) ∧
      (∀ j : ℕ, j ∈ V ↔ a ≤ ((j:ℝ)+t)/r ∧ ((j:ℝ)+t)/r ≤ b))
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ U, f i) - x/r*((∑ i : Fin m, f i.val)/(m:ℝ))*(V.card:ℝ)| ≤
      4+2*(x/r) := by
  obtain ⟨a, b, hleftU, hleftV, hU, hV⟩ := hmesh
  let P (z : ℝ) := a ≤ z ∧ z ≤ b
  have hinside (z : ℝ) (ha : a < z) (hb : z < b) : P z := ⟨ha.le, hb.le⟩
  have hinterval (z₁ z₂ z₃ : ℝ) (h₁ : z₁ ≤ z₂) (h₂ : z₂ ≤ z₃)
      (hP₁ : P z₁) (hP₃ : P z₃) : P z₂ :=
    ⟨hP₁.1.trans h₁, h₂.trans hP₃.2⟩
  have hfilterU {dec : DecidablePred (fun i : ℕ => P (((i:ℝ)+y)/x))} :
      @Finset.filter ℕ (fun i : ℕ => P (((i:ℝ)+y)/x)) dec U = U := by
    letI := dec
    exact Finset.filter_eq_self.mpr (fun i hi => (hU i).mp hi)
  have hfilterV {dec : DecidablePred (fun i : ℕ => P (((i:ℝ)+t)/r))} :
      @Finset.filter ℕ (fun i : ℕ => P (((i:ℝ)+t)/r)) dec V = V := by
    letI := dec
    exact Finset.filter_eq_self.mpr (fun i hi => (hV i).mp hi)
  let avg := (∑ i : Fin m, f i.val)/(m:ℝ)
  let d := max (b-a) 0
  have hweight : |(∑ i ∈ U, f i) - x*d*avg| ≤ 4 := by
    have hh := MinorMeshWeight.bound a b x y hx P (fun _ hP => hP) hinside
      hinterval U (fun i hi => (hU i).mpr hi) hleftU f m hm hf hp
    rwa [hfilterU] at hh
  have hcount : |(V.card:ℝ)-r*d| ≤ 2 := by
    have hh := MinorMesh.bound a b r t hr P (fun _ hP => hP) hinside
      V (fun i hi => (hV i).mpr hi) hleftV
    rwa [hfilterV] at hh
  have havg := MinorMeshWeight.average_bounds f m hm hf
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have havg₁ : avg ≤ 1 := havg.2.trans
    ((div_le_iff₀ (by linarith only [hm₁] : 0 < (m:ℝ))).mpr (by simpa only [one_mul] using hm₁))
  have hratio : 0 ≤ x/r := div_nonneg hx.le hr.le
  have hprod : x/r*avg*(r*d) = x*d*avg := by
    calc
      _ = (x/r*r)*d*avg := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hr.ne']
  have hdiff : |x*d*avg - x/r*avg*(V.card:ℝ)| ≤ 2*(x/r) := by
    rw [← hprod, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hratio havg.1), abs_sub_comm]
    calc
      _ ≤ x/r*avg*2 := mul_le_mul_of_nonneg_left hcount (mul_nonneg hratio havg.1)
      _ ≤ x/r*1*2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left havg₁ hratio) (by norm_num)
      _ = _ := by ring
  change |(∑ i ∈ U, f i) - x/r*avg*(V.card:ℝ)| ≤ 4+2*(x/r)
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hweight
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hdiff
  exact abs_le.mpr ⟨by linarith only [hw₁, hd₁], by linarith only [hw₂, hd₂]⟩

end BPSW.MinorMeshCompare

#check @BPSW.MinorMeshCompare.bound
#print axioms BPSW.MinorMeshCompare.bound
