import BPSW.MassFilter

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassRamp BPSW.MassData

namespace BPSW.MassTarget


def composites (n : ℕ) := Finset.Ioc n (2*n) \ primes n

noncomputable def total (s r p m : ℕ) :=
  scale (N s m) * ∑ i ∈ composites (N s m),
    MassFilter.weight p (denom s r p) i * (F s m i - center s m)

def Correlation (s r p m : ℕ) := total s r p m ≤ center s m / 16

variable {s r p m u : ℕ}

theorem sufficient (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (hu : 4*p+3 ≤ u) (hu' : u = m / step r p)
    (a : MassCriterion.Ready s m (N s m) (hi p u) (lo p u) (capValue s))
    (h : Correlation s r p m) : MassReady.Signed s r p m := by
  let G := MassFilter.weight p (denom s r p)
  unfold MassReady.Signed
  rw [← hu']
  refine ⟨G,fun i _ => MassFilter.range _ _ i,?_,?_⟩
  · intro i hi' hi
    have hh := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi').1).1
    exact MassFilter.full (Finset.mem_sdiff.mp hi').1 hi
      (MassRamp.both hs c.pos hu hu' hh a.dyad).2
  · refine le_trans (le_of_eq ?_) h
    unfold total
    congr 1
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi ht => ?_)
    · obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hl).1,hh⟩
    obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp hi
    have hv := MassFilter.vanish hl (fun he => ht (Finset.mem_sdiff.mpr ⟨he,hh⟩))
      (MassRamp.both hs c.pos hu hu' hl a.dyad).1
    unfold G
    rw [hv,zero_mul]

theorem reduction (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (h : ∃ᶠ m : ℕ in atTop, Correlation s r p m) :
    ∃ᶠ m : ℕ in atTop, BoxPrime.Lower (1/368640) s m := by
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  apply MassReady.reduction hs c
  apply (h.and_eventually ((MassReady.ready hs c).and
    (eventually_ge_atTop ((4*p+3)*step r p)))).mono
  rintro m ⟨hc,ha,hm⟩
  exact sufficient hs c ((Nat.le_div_iff_mul_le hw).mpr hm) rfl ha hc

end BPSW.MassTarget

#check @BPSW.MassTarget.sufficient
#check @BPSW.MassTarget.reduction
#print axioms BPSW.MassTarget.sufficient
#print axioms BPSW.MassTarget.reduction
