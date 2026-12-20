import BPSW.PrimeModel
import Mathlib.Data.Nat.Totient

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortPair BPSW.PrimeModel

namespace BPSW.PrimeMask

variable {z m : ℕ} {S : Finset ℕ}

def mask (m z : ℕ) := (Finset.Icc 1 z).filter fun r => r.Prime ∧ ¬r ∣ m

theorem mem {r : ℕ} : r ∈ mask m z ↔ r.Prime ∧ r ≤ z ∧ ¬r ∣ m := by
  simp only [mask,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.pos,h.2.1⟩,h.1,h.2.2⟩⟩

theorem prime (m z : ℕ) : Primes (mask m z) := fun _ h => (mem.mp h).1

theorem full (hz : 1 ≤ z) (hp : Primes S) (hc : ∀ r : ℕ, r.Prime → r ≤ z → r ∈ S) :
    Real.log ((z:ℝ)+1) * model S inv ≤ 1 := by
  have he : free z S = {1} := by
    ext n
    rw [free,Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hl,hu⟩,h⟩
      by_contra hn
      obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hn
      exact h r (hc r hr ((Nat.le_of_dvd hl hd).trans hu)) hd
    · rintro rfl
      exact ⟨⟨le_rfl,hz⟩,fun p h hd => (hp p h).ne_one (Nat.eq_one_of_dvd_one hd)⟩
  refine (PrimeModel.lower z hp).trans ?_
  simp [mass,he,inv]

theorem totient (m : ℕ) :
    (Nat.totient m:ℝ) = m * model m.primeFactors inv := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors m)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
    Rat.cast_inv,model,inv,one_div] using h

theorem bound (hz : 1 ≤ z) (hm : 0 < m) :
    model (mask m z) inv * m.totient * Real.log ((z:ℝ)+1) ≤ m := by
  let S := mask m z ∪ m.primeFactors
  have hp : Primes S := fun p h =>
    (Finset.mem_union.mp h).elim (prime m z p) Nat.prime_of_mem_primeFactors
  have hs : Disjoint (mask m z) m.primeFactors := Finset.disjoint_left.mpr
    fun _ h hh => (mem.mp h).2.2 (Nat.dvd_of_mem_primeFactors hh)
  have hc (p) (hr : Nat.Prime p) (hu : p ≤ z) : p ∈ S := by
    by_cases h : p ∣ m
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hr,h,hm.ne'⟩)
    exact Finset.mem_union_left _ (mem.mpr ⟨hr,hu,h⟩)
  have hh := mul_le_mul_of_nonneg_left (full hz hp hc) (Nat.cast_nonneg (α := ℝ) m)
  rw [mul_one,model,Finset.prod_union hs] at hh
  rw [totient,model,model]
  exact le_trans (le_of_eq (by ring)) hh

theorem limits {p : ℕ} (h : p ∈ mask m z) :
    0 ≤ inv p ∧ inv p ≤ 1/2 ∧ inv p ≤ 3/p := by
  have hh := (mem.mp h).1.two_le
  unfold inv
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh),
    div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)⟩

end BPSW.PrimeMask

#check @BPSW.PrimeMask.mem
#check @BPSW.PrimeMask.prime
#check @BPSW.PrimeMask.full
#check @BPSW.PrimeMask.totient
#check @BPSW.PrimeMask.bound
#check @BPSW.PrimeMask.limits
#print axioms BPSW.PrimeMask.mem
#print axioms BPSW.PrimeMask.prime
#print axioms BPSW.PrimeMask.full
#print axioms BPSW.PrimeMask.totient
#print axioms BPSW.PrimeMask.bound
#print axioms BPSW.PrimeMask.limits
