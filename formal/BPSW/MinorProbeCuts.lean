import BPSW.MinorScore
import BPSW.MinorFiniteProbe

set_option Elab.async false

open scoped BigOperators

namespace BPSW.MinorProbeCuts

open MinorScore (Cuts)
open MinorLine (Vec)
open MinorCompanion (tau)
open MinorFiniteProbe (probe)

theorem le (a b c d : ℝ) : Cuts (fun x => a+x*b ≤ c+x*d) 1 := by
  by_cases hbd : b ≤ d
  · apply MinorScore.mono
    intro x y hxy hx
    have hstep := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hbd)
    nlinarith only [hx, hstep]
  · apply MinorScore.anti
    intro x y hxy hy
    have hstep := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (le_of_not_ge hbd))
    nlinarith only [hy, hstep]

theorem lt (a b c d : ℝ) : Cuts (fun x => a+x*b < c+x*d) 1 := by
  by_cases hbd : b ≤ d
  · apply MinorScore.mono
    intro x y hxy hx
    have hstep := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hbd)
    nlinarith only [hx, hstep]
  · apply MinorScore.anti
    intro x y hxy hy
    have hstep := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (le_of_not_ge hbd))
    nlinarith only [hy, hstep]

private theorem witness (z w : Vec) (j Q : ℕ) (m : ℤ) :
    Cuts (fun r => (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r) 2 := by
  let a : ℝ := (Q:ℝ)*((j:ℝ)*w.1-(m:ℝ)*z.1)
  let b : ℝ := (Q:ℝ)*((j:ℝ)*w.2-(m:ℝ)*z.2)
  refine MinorScore.change
    (MinorScore.both (le (-(z.1:ℝ)) (-(z.2:ℝ)) a b) (le a b z.1 z.2)) ?_
  intro r
  have he : (Q:ℝ)*((j:ℝ)*tau w r-(m:ℝ)*tau z r) = a+r*b := by
    dsimp only [tau, a, b]
    ring
  have ha : (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| = |a+r*b| := by
    rw [← he, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q)]
  change (-(z.1:ℝ)+r * -(z.2:ℝ) ≤ a+r*b ∧ a+r*b ≤ (z.1:ℝ)+r*z.2) ↔
    (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r
  rw [ha, abs_le, tau]
  constructor <;> intro h <;> exact ⟨by linarith only [h.1], h.2⟩

/-- Each candidate integer witness gives two affine comparisons. -/
theorem cuts (z w : Vec) {j : ℕ} (hj : 0 < j) (Q : ℕ) :
    Cuts (probe z w j Q) (16*j) := by
  let M := Finset.Icc (-(2*(j:ℤ))-1) (3*(j:ℤ)+1)
  let A (m : ℤ) (r : ℝ) := (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r
  have hc : Cuts (probe z w j Q) (∑ _ ∈ M, 2) := by
    apply MinorScore.combine (S := M) (A := A) (k := fun _ => 2)
    · intro m _
      exact witness z w j Q m
    · intro r t h
      change (∃ m ∈ M, A m r) ↔ ∃ m ∈ M, A m t
      constructor
      · rintro ⟨m, hm, hr⟩
        exact ⟨m, hm, (h m hm).mp hr⟩
      · rintro ⟨m, hm, ht⟩
        exact ⟨m, hm, (h m hm).mpr ht⟩
  apply MinorScore.weaken hc
  rw [Finset.sum_const, nsmul_eq_mul]
  change M.card*2 ≤ 16*j
  have hM : M.card ≤ 8*j := MinorFiniteProbe.count hj
  omega

end BPSW.MinorProbeCuts

#check @BPSW.MinorProbeCuts.le
#check @BPSW.MinorProbeCuts.lt
#check @BPSW.MinorProbeCuts.cuts
#print axioms BPSW.MinorProbeCuts.le
#print axioms BPSW.MinorProbeCuts.lt
#print axioms BPSW.MinorProbeCuts.cuts
