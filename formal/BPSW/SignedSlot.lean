import BPSW.SignedClass
import BPSW.GramTransfer

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignedSlot


open BPSW.ArcTask BPSW.SignalPhase BPSW.ArcGrid BPSW.GramTransfer

def estimate (b w H : ℕ) (S : Finset ℕ) (D : ℕ → ℝ) : Prop :=
  ∀ (f : ℕ) [NeZero f], f ≤ b^64 → f ≤ w →
    ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → ∀ k ∈ freq (degree b),
      ‖∑ n ∈ S, (D n:ℂ) * rot (period b) H k n * χ n‖ ≤ H/(b:ℝ)^240

theorem reduce {b w Y H : ℕ} {S A : Finset ℕ} {c : ℝ} (hH : 0 < H)
    (hs : ∀ n ∈ S, 0 < n) (hw : b^64 ≤ w)
    (h : estimate b w H S (ShiftTriangle.delta w c)) :
    signed b Y H A S (ShiftTriangle.delta w c) := by
  intro q hq t ht r hr z x E k hk
  have hq' : q ≤ b^64 := (Finset.mem_Icc.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1).2
  have hk' : k ∈ freq (degree b) := (Finset.mem_filter.mp hk).1
  unfold left
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : 0 < (H:ℝ))]
  rw [div_mul_eq_mul_div,one_mul]
  refine SignedClass.bound S (fun n => (ShiftTriangle.delta w c n:ℂ) * rot (period b) H k n)
    x ?_ (by positivity) ?_
  · intro n hn hne
    refine PairRough.delta_coprime (hs n hn) (c := c) (w := w) ?_ ?_
    · intro hz
      exact hne (by simp [hz])
    intro p _ hdiv
    exact (Nat.le_of_dvd (NeZero.pos q) hdiv).trans (hq'.trans hw)
  intro f hf hd χ hχ
  have hle := (Nat.le_of_dvd (NeZero.pos q) hd).trans hq'
  exact h f hle (hle.trans hw) χ hχ k hk'

end BPSW.SignedSlot

#check @BPSW.SignedSlot.reduce
#print axioms BPSW.SignedSlot.reduce
