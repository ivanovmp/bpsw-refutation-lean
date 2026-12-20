import BPSW.HitDesign
import BPSW.MasterLaw

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.MasterAverage BPSW.HitDesign

namespace BPSW.SieveAccess

variable {ι : Type*} [Fintype ι] {d : ℕ}

private theorem dvd_iff_subset {S : Finset ℕ} (hS : Primes S) {f : ℕ}
    (hf : Squarefree f) : f ∣ modulus S ↔ f.primeFactors ⊆ S := by
  constructor
  · intro h
    simpa only [show (modulus S).primeFactors = S from Nat.primeFactors_prod hS] using
      Nat.primeFactors_mono h (MasterLaw.squarefree hS).ne_zero
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hf]
    exact Finset.prod_dvd_prod_of_subset _ _ _ h

/-- A divisor of the full squarefree label modulus is accessible precisely
when all its prime factors are selected. -/
theorem chance_eq (G : Pool ι d) (f : ℕ) (hdiv : f ∣ modulus G.S) :
    chance G.S G.p (fun S => f ∣ modulus S) = ∏ r ∈ f.primeFactors, G.p r := by
  have hf : Squarefree f := (MasterLaw.squarefree G.highPrime).squarefree_of_dvd hdiv
  have hSub : f.primeFactors ⊆ G.S := (dvd_iff_subset G.highPrime hf).mp hdiv
  calc
    _ = ∑ S ∈ G.S.powerset,
        if f.primeFactors ⊆ S then JointBernoulli.bernoulliWeight G.S G.p S else 0 := by
      simp only [chance, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      have hPrime : Primes S := fun p hp => G.highPrime p (Finset.mem_powerset.mp hS hp)
      have hIff := dvd_iff_subset hPrime hf
      by_cases hContains : f.primeFactors ⊆ S
      · rw [if_pos (hIff.mpr hContains), if_pos hContains]
      · rw [if_neg (fun h => hContains (hIff.mp h)), if_neg hContains]
    _ = _ := by
      have hDec : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
        Subsingleton.elim (α := DecidableEq ℕ) _ _
      have h := MasterThinning.sum_containing_eq_prod G.S f.primeFactors G.p hSub
      rw [hDec] at h
      simpa only [Finset.sum_filter] using h

/-- Accessibility of a prescribed positive divisor has the decay of the
product of the local inclusion probabilities. -/
theorem bound (G : Pool ι d) (f : ℕ) (hf : 0 < f) :
    chance G.S G.p (fun S => f ∣ modulus S) ≤ (f : ℝ) ^ (-89 / 100 : ℝ) := by
  by_cases hdiv : f ∣ modulus G.S
  · have hSq : Squarefree f := (MasterLaw.squarefree G.highPrime).squarefree_of_dvd hdiv
    have hSub := (dvd_iff_subset G.highPrime hSq).mp hdiv
    rw [chance_eq G f hdiv]
    calc
      _ ≤ ∏ r ∈ f.primeFactors, (r : ℝ) ^ (-89 / 100 : ℝ) := by
        apply Finset.prod_le_prod
        · intro r hr
          exact (G.prob r (hSub hr)).1
        · intro r hr
          have hpr := (G.prob r (hSub hr)).1
          have hsmall := G.small r (hSub hr)
          linarith only [hpr, hsmall]
      _ = _ := by
        rw [Real.finsetProd_rpow _ _ (fun r _ => Nat.cast_nonneg r), ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hSq]
  · unfold chance
    rw [Finset.sum_filter]
    calc
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro A hA
        exact if_neg (fun haDvd => hdiv
          (haDvd.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hA))))
      _ ≤ _ := Real.rpow_nonneg (by exact_mod_cast hf.le) _

end BPSW.SieveAccess

#check @BPSW.SieveAccess.chance_eq
#check @BPSW.SieveAccess.bound
#print axioms BPSW.SieveAccess.chance_eq
#print axioms BPSW.SieveAccess.bound
