import BPSW.PrimeMask
import BPSW.PrimeClassPrice
import BPSW.SieveMain

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 750000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortJoin BPSW.ShortPair BPSW.ShortSieve BPSW.ShortCount
open BPSW.PrimeModel BPSW.PrimeMask

namespace BPSW.PrimeSift

variable {A B m z M : ℕ} {S : Finset ℕ}

def base (A B m a : ℕ) := (Finset.Ioc A B).filter fun n => Nat.ModEq m n a
def primes (A B m a : ℕ) := (base A B m a).filter Nat.Prime
noncomputable def scale (A B m : ℕ) := ((B:ℝ)-A)/m

theorem length (s : Pack S M z) (hp : Primes S) : s.U.card ≤ M := by
  have he (V) (hV : V ∈ s.U) : Primes V := fun p h => hp p (s.iu _ hV h)
  have hc : s.U.card ≤ (Finset.Icc 1 M).card := by
    refine Finset.card_le_card_of_injOn modulus ?_ ?_
    · exact fun V hV => Finset.mem_Icc.mpr
        ⟨Finset.prod_pos fun p h => (he V hV p h).pos,s.lu V hV⟩
    · intro V hV W hW h
      exact (Nat.primeFactors_prod (he V hV)).symm.trans
        ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (he W hW)))
  simpa using hc

theorem error (a : ℕ) (s : Pack (mask m z) M z) (hab : A ≤ B) (hm : 0 < m) :
    err s.U (price (base A B m a) (fun _ => 1) Nat.primeFactors)
      inv (scale A B m) ≤ M := by
  calc
    _ ≤ ∑ _V ∈ s.U, (1:ℝ) := by
      refine Finset.sum_le_sum fun V hV => PrimeClassPrice.bound a hab hm ?_ ?_
      · exact fun r hr => (mem.mp (s.iu _ hV hr)).1
      · exact fun r hr => (mem.mp (s.iu _ hV hr)).2.2
    _ ≤ _ := by simpa using length s (prime m z)

theorem survivors (A B m a z : ℕ) :
    ((primes A B m a).card:ℝ) ≤
      count (base A B m a) (fun _ => 1) Nat.primeFactors (mask m z) + z := by
  let T := (base A B m a).filter fun n => Disjoint (mask m z) n.primeFactors
  have he : count (base A B m a) (fun _ => 1) Nat.primeFactors (mask m z) = (T.card:ℝ) := by
    simp only [count,← Finset.sum_filter,T,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have hs : primes A B m a ⊆ T ∪ Finset.Icc 1 z := by
    intro n hn
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hn
    by_cases h : n ≤ z
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hp.pos,h⟩)
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl,Finset.disjoint_left.mpr ?_⟩)
    intro r hr hr'
    have hh := (Nat.prime_dvd_prime_iff_eq (mem.mp hr).1 hp).mp
      (Nat.dvd_of_mem_primeFactors hr')
    exact h (hh ▸ (mem.mp hr).2.1)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc] at hc
  exact_mod_cast (show (primes A B m a).card ≤ T.card + z by omega)

theorem upper (a : ℕ) (hab : A ≤ B) (hm : 0 < m) (hz : 1 ≤ z) :
    ((primes A B m a).card:ℝ) ≤
      scale A B m * (2 * model (mask m z) inv) + (z:ℝ)^440 + z := by
  obtain ⟨s,h,herr⟩ := uniform z hz (mask m z) (prime m z) (fun _ hr => (mem.mp hr).2.1)
    218 ⟨109,rfl⟩ inv (fun _ hr => limits hr)
  have he := SieveMain.fee_le (by decide : 217 ≤ 218)
  have hn : 0 ≤ scale A B m :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) (Nat.cast_nonneg _)
  have hg (r) (hr : r ∈ mask m z) : 0 ≤ inv r ∧ inv r ≤ 1 :=
    ⟨(limits hr).1,(limits hr).2.1.trans (by norm_num)⟩
  have hh := (estimate s h herr (by linarith only [he]) hg hn
    (base A B m a) (fun _ => 1) (fun _ _ => zero_le_one) Nat.primeFactors).2
  have hp : 0 ≤ model (mask m z) inv :=
    Finset.prod_nonneg fun r hr => sub_nonneg.mpr (hg r hr).2
  have hdiv : model (mask m z) inv / (1 - ShortTail.fee 218) ≤ 2 * model (mask m z) inv := by
    rw [div_le_iff₀ (by linarith only [he])]
    nlinarith only [mul_le_mul_of_nonneg_right he hp]
  refine (survivors A B m a z).trans (add_le_add (hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left hdiv hn) ?_)) le_rfl)
  simpa only [Nat.cast_pow] using error a s hab hm

end BPSW.PrimeSift

#check @BPSW.PrimeSift.length
#check @BPSW.PrimeSift.error
#check @BPSW.PrimeSift.survivors
#check @BPSW.PrimeSift.upper
#print axioms BPSW.PrimeSift.length
#print axioms BPSW.PrimeSift.error
#print axioms BPSW.PrimeSift.survivors
#print axioms BPSW.PrimeSift.upper
