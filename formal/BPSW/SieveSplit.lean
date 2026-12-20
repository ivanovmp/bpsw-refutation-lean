import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.SieveSplit

/-- The product of the distinct prime factors larger than the cutoff. -/
def rough (n z : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => z < p), p

private theorem factorization_one {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hSquare : ¬p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hlo := hp.factorization_pos_of_dvd hn.ne' hpn
  have hhi : ¬2 ≤ n.factorization p := fun h =>
    hSquare ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h)
  omega

private theorem prime_products_coprime (M R : Finset ℕ) (e f : ℕ → ℕ)
    (hM : ∀ p ∈ M, p.Prime) (hR : ∀ p ∈ R, p.Prime) (hDis : Disjoint M R) :
    (∏ p ∈ M, p ^ e p).Coprime (∏ p ∈ R, p ^ f p) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact Nat.coprime_pow_primes (e p) (f q) (hM p hp) (hR q hq)
    (fun he => Finset.disjoint_left.mp hDis hp (he.symm ▸ hq))

private theorem prime_product_dvd (T : Finset ℕ) {n : ℕ}
    (h : T ⊆ n.primeFactors) : (∏ p ∈ T, p) ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd n)

/-- Split the full paid part, the squarefree small label part, and the
squarefree rough part under local hypotheses sorted by the cutoff. -/
theorem split (n d Q a z : ℕ) (hn : 0 < n) (hd : 0 < d) (hq : 0 < Q) (hc : d.Coprime Q)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ z →
      (p ∣ d ∧ n.factorization p ≤ d.factorization p) ∨ (p ∣ Q ∧ p ∣ a + 1 ∧ ¬p ^ 2 ∣ n))
    (hl : ∀ p : ℕ, p.Prime → p ∣ n → z < p → ¬p ^ 2 ∣ n) :
    ∃ m j : ℕ, n = m * j * rough n z ∧ m.Coprime j ∧ (m * j).Coprime (rough n z) ∧
      m ∣ d ∧ j ∣ Q ∧ j ∣ a + 1 := by
  let T := n.primeFactors.filter fun p => p ≤ z
  let M := T.filter fun p => p ∣ d
  let J := T.filter fun p => ¬p ∣ d
  let R := n.primeFactors.filter fun p => z < p
  let m := ∏ p ∈ M, p ^ n.factorization p
  let j := ∏ p ∈ J, p
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ∣ n ∧ p ≤ z := by
    obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp', Nat.dvd_of_mem_primeFactors hp', hcut⟩
  have hM (p : ℕ) (hp : p ∈ M) : p.Prime ∧ p ∣ d ∧ n.factorization p ≤ d.factorization p := by
    obtain ⟨hsmall, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpn, hcut⟩ := hT p hsmall
    rcases hs p hPrime hpn hcut with hp1 | hp2
    · exact ⟨hPrime, hp1.1, hp1.2⟩
    · exact (Nat.not_coprime_of_dvd_of_dvd hPrime.one_lt hpd hp2.1 hc).elim
  have hJ (p : ℕ) (hp : p ∈ J) : p.Prime ∧ p ∣ Q ∧ p ∣ a + 1 ∧ n.factorization p = 1 := by
    obtain ⟨hsmall, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpn, hcut⟩ := hT p hsmall
    obtain ⟨hpq, hpa, hSquare⟩ := (hs p hPrime hpn hcut).resolve_left (fun h => hpd h.1)
    exact ⟨hPrime, hpq, hpa, factorization_one hn hPrime hpn hSquare⟩
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ n.factorization p = 1 := by
    obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
    have hPrime := Nat.prime_of_mem_primeFactors hp'
    have hpn := Nat.dvd_of_mem_primeFactors hp'
    exact ⟨hPrime, factorization_one hn hPrime hpn (hl p hPrime hpn hcut)⟩
  have hJPower : (∏ p ∈ J, p ^ n.factorization p) = j :=
    Finset.prod_congr rfl fun p hp => by rw [(hJ p hp).2.2.2, pow_one]
  have hRPower : (∏ p ∈ R, p ^ n.factorization p) = rough n z :=
    Finset.prod_congr rfl fun p hp => by rw [(hR p hp).2, pow_one]
  have hTProd : (∏ p ∈ T, p ^ n.factorization p) = m * j := by
    rw [← hJPower]
    exact (Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ d)
      (fun p => p ^ n.factorization p)).symm
  have hProd : n = m * j * rough n z := by
    calc
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn.ne'
      _ = (∏ p ∈ T, p ^ n.factorization p) * ∏ p ∈ R, p ^ n.factorization p := by
        simpa only [T, R, not_le] using
          (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ z)
            (fun p => p ^ n.factorization p)).symm
      _ = _ := by rw [hTProd, hRPower]
  have hmd : m ∣ d := by
    have hMd : M ⊆ d.primeFactors := fun p hp =>
      (hM p hp).1.mem_primeFactors (hM p hp).2.1 hd.ne'
    calc
      _ ∣ ∏ p ∈ M, p ^ d.factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hM p hp).2.2
      _ ∣ ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hMd
      _ = _ := (Nat.prod_primeFactors_pow_factorization hd.ne').symm
  have hjQ : j ∣ Q := prime_product_dvd J fun p hp =>
    (hJ p hp).1.mem_primeFactors (hJ p hp).2.1 hq.ne'
  have hja : j ∣ a + 1 := prime_product_dvd J fun p hp =>
    (hJ p hp).1.mem_primeFactors (hJ p hp).2.2.1 (Nat.succ_ne_zero a)
  have hTR : Disjoint T R := Finset.disjoint_left.mpr fun p hp hpr =>
    (not_lt_of_ge ((hT p hp).2.2)) (Finset.mem_filter.mp hpr).2
  have hmR : m.Coprime (rough n z) := by
    simpa only [m, R, rough, pow_one] using prime_products_coprime M R n.factorization (fun _ => 1)
      (fun p hp => (hM p hp).1) (fun p hp => (hR p hp).1)
      (hTR.mono_left (Finset.filter_subset _ _))
  have hjR : j.Coprime (rough n z) := by
    simpa only [j, R, rough, pow_one] using prime_products_coprime J R (fun _ => 1) (fun _ => 1)
      (fun p hp => (hJ p hp).1) (fun p hp => (hR p hp).1)
      (hTR.mono_left (Finset.filter_subset _ _))
  exact ⟨m, j, hProd, hc.of_dvd hmd hjQ, Nat.coprime_mul_iff_left.mpr ⟨hmR, hjR⟩, hmd, hjQ, hja⟩

end BPSW.SieveSplit

#check @BPSW.SieveSplit.split
#print axioms BPSW.SieveSplit.split
