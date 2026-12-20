import BPSW.PerronSwap
import BPSW.PerronDistance

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronRight


open Complex BPSW.PerronRect BPSW.PerronKernel BPSW.PerronDistance

noncomputable def mass (w : ℕ → ℂ) (c : ℝ) (n : ℕ) :=
  ‖w n‖ * Real.exp (-c*Real.log n)

noncomputable def line (B : ℂ → ℂ) (y : ℕ) (z : ℂ) := B z * F (Real.log (point y)) z

noncomputable def lag (y n : ℕ) := Real.log (point y) - Real.log n

noncomputable def cost (c T : ℝ) (y n : ℕ) :=
  vert (F (lag y n)) c T - (if n ≤ y then (2:ℂ)*↑Real.pi else 0)

structure Input (w : ℕ → ℂ) (B : ℂ → ℂ) (c : ℝ) : Prop where
  zero : w 0 = 0
  absolute : Summable (mass w c)
  eqn : ∀ t : ℝ, let z : ℂ := c+t*I
    HasSum (fun n => w n * Complex.exp (-z * ↑(Real.log n))) (B z)

variable {w : ℕ → ℂ} {B : ℂ → ℂ} {c T : ℝ}

theorem series (h : Input w B c) (hc : 1 ≤ c) (ht : 0 ≤ T) (y : ℕ) :
    HasSum (fun n => w n * vert (F (lag y n)) c T) (vert (line B y) c T) := by
  refine PerronSwap.swap w (lag y) _ hc ht ?_ ?_
  · refine (h.absolute.mul_left (Real.exp (c*Real.log (point y)))).congr ?_
    intro n
    unfold mass lag
    rw [mul_sub,sub_eq_add_neg,Real.exp_add,neg_mul]
    ring
  intro t
  let z : ℂ := c+t*I
  refine ((h.eqn t).mul_right (F (Real.log (point y)) z)).congr_fun ?_
  intro n
  symm
  change w n * Complex.exp (-z * ↑(Real.log n)) * F _ z = w n * F _ z
  unfold F lag
  rw [Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add,neg_mul]
  ring

theorem error (h : Input w B c) (hc : 1 ≤ c) (ht : 0 ≤ T) (y : ℕ) :
    HasSum (fun n => w n * cost c T y n)
      (vert (line B y) c T - (∑ n ∈ Finset.Icc 1 y, w n) * ((2:ℂ)*↑Real.pi)) := by
  have he : HasSum (fun n => w n * (if n ≤ y then (2:ℂ)*↑Real.pi else 0))
      ((∑ n ∈ Finset.Icc 1 y, w n) * ((2:ℂ)*↑Real.pi)) := by
    rw [Finset.sum_mul]
    have ha := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.Icc 1 y)
      (f := fun n => w n * (if n ≤ y then (2:ℂ)*↑Real.pi else 0))
    have hh : ∀ n ∉ Finset.Icc 1 y, w n * (if n ≤ y then (2:ℂ)*↑Real.pi else 0) = 0 := by
      intro n hn
      by_cases hz : n = 0
      · simp [hz,h.zero]
      have hny : ¬n ≤ y := fun hle => hn (Finset.mem_Icc.mpr ⟨by omega,hle⟩)
      simp [hny]
    have hf := ha hh
    convert hf using 1
    exact Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_Icc.mp hn).2]
  simpa only [cost,mul_sub] using (series h hc ht y).sub he

end BPSW.PerronRight

#check @BPSW.PerronRight.series
#check @BPSW.PerronRight.error
#print axioms BPSW.PerronRight.series
#print axioms BPSW.PerronRight.error
