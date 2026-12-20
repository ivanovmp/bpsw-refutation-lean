import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.DiffMean


open Set

structure Envelope (A B a b : ℝ) (g : ℝ → ℝ) : Prop where
  range : ∀ x ∈ Icc A B, a ≤ g x ∧ g x ≤ b
  anti : AntitoneOn g (Icc A B)

theorem step {A B C a b h : ℝ} {f g : ℝ → ℝ} (hh : 0 < h) (hc : B+h ≤ C)
    (hf : ∀ x ∈ Icc A C, HasDerivAt f (-g x) x)
    (hg : Envelope A C a b g) :
    Envelope A B (h*a) (h*b) (fun x => f x - f (x+h)) := by
  have h₁ (x : ℝ) (hx : x ∈ Icc A B) : x ∈ Icc A C :=
    ⟨hx.1,by linarith only [hx.2,hh,hc]⟩
  have h₂ (x : ℝ) (hx : x ∈ Icc A B) : x+h ∈ Icc A C :=
    ⟨by linarith only [hx.1,hh],by linarith only [hx.2,hc]⟩
  constructor
  · intro x hx
    have hu : Icc x (x+h) ⊆ Icc A C := Icc_subset_Icc hx.1 (h₂ x hx).2
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f (fun t => -g t)
      (show x < x+h by linarith)
      (fun t ht => (hf t (hu ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hu (Ioo_subset_Icc_self ht)))
    rw [add_sub_cancel_left,eq_div_iff hh.ne'] at he
    obtain ⟨hl,hr⟩ := hg.range c (hu (Ioo_subset_Icc_self hc'))
    constructor
    · linarith only [he,mul_le_mul_of_nonneg_left hl hh.le]
    · linarith only [he,mul_le_mul_of_nonneg_left hr hh.le]
  · have hd (x : ℝ) (hx : x ∈ Icc A B) :
        HasDerivAt (fun t => f t - f (t+h)) (-g x - -g (x+h)) x :=
      (hf x (h₁ x hx)).sub (HasDerivAt.comp_add_const x h (hf (x+h) (h₂ x hx)))
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc A B)
      (f' := fun x => -g x - -g (x+h))
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have ht := interior_subset hx
    exact sub_nonpos.mpr (neg_le_neg (hg.anti (h₁ x ht) (h₂ x ht) (by linarith)))

end BPSW.DiffMean

#check @BPSW.DiffMean.step
#print axioms BPSW.DiffMean.step
