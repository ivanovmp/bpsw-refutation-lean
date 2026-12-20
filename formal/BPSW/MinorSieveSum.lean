import BPSW.MinorSieveError
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorSieveSum


open BPSW.MinorSieveError
variable {S : Finset ℕ} {R : ℕ}

def clear (S : Finset ℕ) (n : ℕ) := ∀ p ∈ S, ¬p ∣ n

private theorem divides (hs : ∀ p ∈ S, p.Prime) (n : ℕ) :
    val S ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · exact fun h p hp => (Finset.dvd_prod_of_mem (fun x => x) hp).trans h
  intro h
  apply Finset.prod_dvd_of_isRelPrime _ h
  intro p hp q hq hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)

theorem avoid (hs : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (if clear S n then (1:ℝ) else 0) =
    ∑ T ∈ S.powerset, if val T ∣ n then (-1:ℝ)^T.card else 0 := by
  let g (p : ℕ) : ℝ := if p ∣ n then -1 else 0
  have h (T : Finset ℕ) (hT : T ∈ S.powerset) :
      (if val T ∣ n then (-1:ℝ)^T.card else 0) = ∏ p ∈ T, g p := by
    simp only [divides (fun p hp => hs p (Finset.mem_powerset.mp hT hp))]
    split
    · rename_i ht
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp => (if_pos (ht p hp)).symm
    · rename_i ht
      push Not at ht
      obtain ⟨p,hp,hn⟩ := ht
      exact (Finset.prod_eq_zero hp (show g p = 0 from if_neg hn)).symm
  rw [Finset.sum_congr rfl h,← Finset.prod_one_add]
  split
  · rename_i hc
    exact (Finset.prod_eq_one fun p hp => by simp [g,hc p hp]).symm
  · rename_i hc
    unfold clear at hc
    push Not at hc
    obtain ⟨p,hp,hn⟩ := hc
    exact (Finset.prod_eq_zero hp (show 1+g p = 0 by simp [g,hn])).symm

theorem euler (S : Finset ℕ) :
    (∏ p ∈ S, (1-1/(p:ℝ)^2)) =
    ∑ T ∈ S.powerset, (-1:ℝ)^T.card * weight (val T) := by
  simp only [sub_eq_add_neg,Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Finset.prod_neg,weight,val,Nat.cast_prod,one_div,Finset.prod_inv_distrib,
    Finset.prod_pow]

theorem split {α : Type} (hs : ∀ p ∈ S, p.Prime)
    (A : Finset α) (N : α → ℕ) (f : α → ℝ) :
    (∑ a ∈ A, if clear S (N a) then f a else 0) =
    ∑ T ∈ S.powerset, (-1:ℝ)^T.card *
      (∑ a ∈ A, if val T ∣ N a then f a else 0) := by
  have h (a : α) : (if clear S (N a) then f a else 0) =
      (if clear S (N a) then (1:ℝ) else 0) * f a := by split <;> simp
  simp_rw [h,avoid hs,Finset.sum_mul,Finset.mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [Finset.sum_comm]

theorem estimate (hs : ∀ p ∈ S, p.Prime) (hr : 0 < R)
    (f : ℕ → ℝ) (a : ℝ) {E B : ℝ} (he : 0 ≤ E) (hb : 0 ≤ B)
    (h1 : ∀ T ∈ S.powerset, val T ≤ R → |f (val T) - weight (val T)*a| ≤ weight (val T)*E)
    (h2 : ∀ T ∈ S.powerset, R < val T → |f (val T) - weight (val T)*a| ≤ weight (val T)*B) :
    |(∑ T ∈ S.powerset, (-1:ℝ)^T.card * f (val T)) -
      (∏ p ∈ S, (1-1/(p:ℝ)^2))*a| ≤ 2*E + 1/(R:ℝ)*B := by
  rw [euler,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [mul_assoc,← mul_sub]
  apply MinorSieveError.bound hs hr _ he hb
  · simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h1
  · simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h2

end BPSW.MinorSieveSum

#check @BPSW.MinorSieveSum.avoid
#check @BPSW.MinorSieveSum.euler
#check @BPSW.MinorSieveSum.split
#check @BPSW.MinorSieveSum.estimate
#print axioms BPSW.MinorSieveSum.avoid
#print axioms BPSW.MinorSieveSum.euler
#print axioms BPSW.MinorSieveSum.split
#print axioms BPSW.MinorSieveSum.estimate
