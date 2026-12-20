import BPSW.MassRough
import BPSW.MassDyad

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter
open BPSW.BoxDyadic (X)

namespace BPSW.MassCriterion


open BPSW.MassBox BPSW.MassRough

variable {s m n z t : ℕ} {M : ℝ} {G : ℕ → ℝ}

def Gap (s m n z t : ℕ) :=
  -(center s m/64) ≤ scale n*((∑ p ∈ rough n z, F s m p) - center s m*(rough n t).card)

def Price (s m n z : ℕ) (M : ℝ) :=
  scale n * (2*((↑(2*n+1:ℕ):ℝ)+1)/z*M) ≤ center s m/64

structure Smooth (s m n z t : ℕ) (G : ℕ → ℝ) : Prop where
  range : ∀ i ∈ rough n t \ primes n, 0 ≤ G i ∧ G i ≤ 1
  full : ∀ i ∈ rough n z \ primes n, Squarefree i → G i = 1
  signed : scale n*(∑ i ∈ rough n t \ primes n, G i*(F s m i-center s m)) ≤ center s m/16

structure Ready (s m n z t : ℕ) (M : ℝ) : Prop where
  dyad : X s m = 2*n
  large : 0 < n
  lo : 2 ≤ t
  order : t ≤ z
  hi : z ≤ n
  pos : 0 ≤ M
  cap : ∀ i ∈ rough n z, F s m i ≤ M
  square : Price s m n z M
  sieve : Gap s m n z t

theorem lower (h : Ready s m n z t M) (hg : Smooth s m n z t G)
    (hp : (n:ℝ)/4 ≤ Real.log (↑(2*n:ℕ):ℝ)*((primes n).card:ℝ)) :
    BoxPrime.Lower (1/368640) s m := by
  have hn := h.large
  have hc : 0 ≤ center s m := by
    unfold center BoxPrime.mass BoxWeight.mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hw (i) (_hi : i ∈ rough n t) : 0 ≤ F s m i := by
    unfold F BoxWeight.weight
    split <;> positivity
  have hu := MassRough.bound (h.lo.trans h.order) h.order hw h.pos h.cap
    (fun i hi => (hg.range i hi).1) hg.full
  have hs : 0 ≤ scale n := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))) (Nat.cast_nonneg _)
  apply MassBox.lower hn h.dyad
  refine MassSqueeze.bound (prime_subset h.hi) (prime_subset (h.order.trans h.hi))
    hc ?_ h.sieve ?_ (fun i hi => (hg.range i hi).2) hg.signed le_rfl
  · rw [scale,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hp]
  · have hh := mul_le_mul_of_nonneg_left hu hs
    rw [mul_add] at hh
    exact hh.trans (add_le_add le_rfl h.square)

theorem eventual (s : ℕ) :
    ∀ᶠ m : ℕ in atTop, 0 < s → ∀ {n z t M G}, Ready s m n z t M →
      Smooth s m n z t G → BoxPrime.Lower (1/368640) s m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 MassDyad.lower
  filter_upwards [eventually_ge_atTop (2*N)] with m hm
  intro hs n z t M G h hg
  have hl : m ≤ BoxDyadic.bits s m := Nat.le_mul_of_pos_left _ (by positivity)
  have hu : BoxDyadic.bits s m < 2*n := by rw [← h.dyad]; exact Nat.lt_two_pow_self
  exact lower h hg (hN n (by omega))

end BPSW.MassCriterion

#check @BPSW.MassCriterion.lower
#check @BPSW.MassCriterion.eventual
#print axioms BPSW.MassCriterion.lower
#print axioms BPSW.MassCriterion.eventual
