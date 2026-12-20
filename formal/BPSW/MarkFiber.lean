import BPSW.MarkSplit
import BPSW.MarkResidue

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkFiber


open BPSW.MarkSplit BPSW.PrimeModel

variable {V T : Finset ℕ} {u v A B : ℕ}

theorem bound (hab : A ≤ B) (hp : Primes V) (ht : T ⊆ V)
    (hv : ∀ p ∈ T, ¬p ∣ v) :
    |cost (Finset.Ioc A B) v V T - ((B:ℝ)-A) * ∏ p ∈ V, inv p| ≤ 1 := by
  have hpt : Primes T := fun p h => hp p (ht h)
  have hd : 0 < modulus T := Finset.prod_pos fun p h => (hpt p h).pos
  obtain ⟨r,hr⟩ := MarkResidue.inverse_class hd (MarkResidue.coprime_product hpt hv)
  have he : cost (Finset.Ioc A B) v V T =
      price ((Finset.Ioc A B).filter (fun n => n ≡ r [MOD modulus T]))
        (fun _ => 1) Nat.primeFactors (V \ T) := by
    rw [price,Finset.sum_filter,cost]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hf : Fiber v u V T ↔ (u ≡ r [MOD modulus T] ∧ V \ T ⊆ u.primeFactors) :=
      and_congr_left' ((MarkResidue.product_iff hpt u v).trans (hr u))
    simp only [hf,ite_and]
  have hi : ∏ p ∈ T, inv p = 1/(modulus T:ℝ) := by
    simp only [inv,Finset.prod_div_distrib,Finset.prod_const_one,modulus,Nat.cast_prod]
  have hx : ((B:ℝ)-A) * ∏ p ∈ V, inv p =
      (((B:ℝ)-A)/modulus T) * ∏ p ∈ V \ T, inv p := by
    rw [← Finset.prod_sdiff ht,hi]
    ring
  rw [he,hx]
  refine PrimeClassPrice.bound r hab hd (fun p h => hp p (Finset.mem_sdiff.mp h).1) ?_
  intro p h hdv
  obtain ⟨hl,hu⟩ := Finset.mem_sdiff.mp h
  have hh : p ∈ (modulus T).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp p hl,hdv,hd.ne'⟩
  rw [modulus,Nat.primeFactors_prod hpt] at hh
  exact hu hh

end BPSW.MarkFiber

#check @BPSW.MarkFiber.bound
#print axioms BPSW.MarkFiber.bound
