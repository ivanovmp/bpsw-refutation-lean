import BPSW.DiffMean
import BPSW.GramTelescoping

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.DiffChain


open BPSW.DiffMean BPSW.ArcNode BPSW.ArcSmooth

structure Chain (V B r : ℕ) (a b : ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) : Prop where
  first : ∀ x ∈ Set.Icc (V:ℝ) ((B:ℝ)+1), HasDerivAt f (g 0 x) x
  more : ∀ i < r, ∀ x ∈ Set.Icc (V:ℝ) ((B:ℝ)+1), HasDerivAt (g i) (-g (i+1) x) x
  last : Envelope V ((B:ℝ)+1) a b (g r)

variable {V B r h : ℕ} {a b : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

theorem shift (hc : Chain V B (r+1) a b f g) (hh : 0 < h) (hb : h ≤ B) :
    Chain V (B-h) r (h*a) (h*b) (fun x => f x - f (x+h))
      (fun i x => g i x - g i (x+h)) := by
  have he : (↑(B-h:ℕ):ℝ)+1+h ≤ (B:ℝ)+1 := by rw [Nat.cast_sub hb]; linarith
  have ht (x : ℝ) (hx : x ∈ Set.Icc (V:ℝ) (↑(B-h:ℕ)+1)) :
      x ∈ Set.Icc (V:ℝ) ((B:ℝ)+1) ∧ x+h ∈ Set.Icc (V:ℝ) ((B:ℝ)+1) := by
    have hh' := Nat.cast_nonneg (α := ℝ) h
    obtain ⟨hl,hu⟩ := hx
    exact ⟨⟨hl, by linarith⟩,⟨by linarith, by linarith⟩⟩
  constructor
  · intro x hx
    exact (hc.first x (ht x hx).1).sub
      (HasDerivAt.comp_add_const x h (hc.first (x+h) (ht x hx).2))
  · intro i hi x hx
    have hp := hc.more i (by omega)
    rw [show -(g (i+1) x - g (i+1) (x+h)) = -g (i+1) x - -g (i+1) (x+h) by ring]
    exact (hp x (ht x hx).1).sub
      (HasDerivAt.comp_add_const x h (hp (x+h) (ht x hx).2))
  · exact DiffMean.step (Nat.cast_pos.mpr hh) he (hc.more r (by omega)) hc.last

theorem base (hc : Chain V B 0 a b f g) (ha : 0 < a) (hb : b ≤ 1/2) :
    ‖∑ n ∈ Finset.Ioc V B, e (f n)‖ ≤ 2/a := by
  have hstep : Envelope (V:ℝ) B a b (fun x => f (x+1)-f x) := by
    have hs := DiffMean.step (f := fun t => -f t) (h := 1) zero_lt_one
      (le_refl ((B:ℝ)+1)) (fun x hx => (hc.first x hx).neg) hc.last
    simpa only [one_mul,neg_sub_neg] using hs
  have hm (n : ℕ) (hn : n ∈ Finset.Ioc V B) : (n:ℝ) ∈ Set.Icc (V:ℝ) B :=
    ⟨Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le,Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2⟩
  refine GramTelescoping.bound (fun n => e (f n)) (fun n => f ((n:ℝ)+1)-f n)
    ha (fun _ _ => (norm_e _).le) ?_ ?_ ?_
  · intro n _
    rw [← e_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  · intro n hn
    obtain ⟨h₁,h₂⟩ := hstep.range n (hm n hn)
    exact ⟨h₁,h₂.trans hb⟩
  · intro i hi k hk hik
    exact hstep.anti (hm i hi) (hm k hk) (Nat.cast_le.mpr hik)

end BPSW.DiffChain

#check @BPSW.DiffChain.shift
#check @BPSW.DiffChain.base
#print axioms BPSW.DiffChain.shift
#print axioms BPSW.DiffChain.base
