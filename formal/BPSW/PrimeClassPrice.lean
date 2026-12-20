import BPSW.PrimeInterval
import BPSW.PrimeModel

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PrimeClassPrice

/-- Forcing prime divisors coprime to the original modulus imposes
one residue class modulo the product modulus. -/
theorem bound {A B m : ℕ} (a : ℕ) {V : Finset ℕ} (hab : A ≤ B) (hm : 0 < m)
    (hp : MasterCrt.Primes V) (hu : ∀ p ∈ V, ¬p ∣ m) :
    |ShortCount.price ((Finset.Ioc A B).filter (fun n => Nat.ModEq m n a))
      (fun _ => 1) Nat.primeFactors V - (((B : ℝ)-A)/m) * ∏ p ∈ V, PrimeModel.inv p| ≤ 1 := by
  let d := modulus V
  let S := Finset.Ioc A B
  let X := S.filter fun n => Nat.ModEq m n a
  have hd : 0 < d := Finset.prod_pos fun p hpV => (hp p hpV).pos
  have hcop : m.Coprime d := Nat.coprime_prod_right_iff.mpr fun p hpV =>
    ((hp p hpV).coprime_iff_not_dvd.mpr (hu p hpV)).symm
  obtain ⟨c,hc₁,hc₂⟩ := Nat.chineseRemainder hcop a 0
  have hDiv (n : ℕ) (hn : 0 < n) : V ⊆ n.primeFactors ↔ d ∣ n := by
    have h := Nat.prod_primeFactors_dvd_iff (n := d) hn.ne'
    have hFactors : d.primeFactors = V := Nat.primeFactors_prod hp
    rw [hFactors] at h
    exact h.symm
  have hFilter : X.filter (fun n => V ⊆ n.primeFactors) =
      S.filter (fun n => Nat.ModEq (m*d) n c) := by
    ext n
    simp only [X, Finset.mem_filter, and_assoc]
    refine and_congr_right fun hn => ?_
    have hn' := (Nat.zero_le A).trans_lt (Finset.mem_Ioc.mp hn).1
    rw [hDiv n hn', ← Nat.modEq_zero_iff_dvd, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact and_congr ⟨fun h => h.trans hc₁.symm, fun h => h.trans hc₁⟩
      ⟨fun h => h.trans hc₂.symm, fun h => h.trans hc₂⟩
  have hPrice : ShortCount.price X (fun _ => 1) Nat.primeFactors V =
      ((S.filter (fun n => Nat.ModEq (m*d) n c)).card : ℝ) := by
    rw [ShortCount.price, ← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hProd : (∏ p ∈ V, PrimeModel.inv p) = 1/(d : ℝ) := by
    change (∏ p ∈ V, 1/(p : ℝ)) = 1/(↑(modulus V) : ℝ)
    rw [Finset.prod_div_distrib, Finset.prod_const_one, modulus, Nat.cast_prod]
  have hNorm : (((B : ℝ)-A)/m) * (∏ p ∈ V, PrimeModel.inv p) = ((B : ℝ)-A)/(↑(m*d : ℕ) : ℝ) := by
    rw [hProd, div_mul_div_comm, mul_one, Nat.cast_mul]
  change |ShortCount.price X (fun _ => 1) Nat.primeFactors V -
    (((B : ℝ)-A)/m) * ∏ p ∈ V, PrimeModel.inv p| ≤ 1
  rw [hPrice,hNorm]
  exact PrimeInterval.count c hab (Nat.mul_pos hm hd)

end BPSW.PrimeClassPrice

#check @BPSW.PrimeClassPrice.bound
#print axioms BPSW.PrimeClassPrice.bound
