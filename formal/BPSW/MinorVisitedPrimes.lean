import BPSW.MinorPlace
import BPSW.MinorTag
import BPSW.MinorVisits

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.BandFamily BPSW.MinorArray BPSW.MinorPlace

namespace BPSW.MinorVisitedPrimes

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b n : ℕ}

def support (W : Finset (Place I P m)) : Finset ℕ :=
  W.biUnion fun a => (Finset.univ : Finset (Fin m × ↥I)).image fun z => (a.1 z.1 z.2).val

theorem mem_support {W : Finset (Place I P m)} {p : ℕ} :
    p ∈ support W ↔ ∃ a ∈ W, ∃ (i : ↥I) (j : Fin m), p = (a.1 j i).val := by
  constructor
  · intro hp
    obtain ⟨a, ha, hf⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨a, ha, i, j, rfl⟩
  · rintro ⟨a, ha, i, j, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩⟩

theorem prime (hf : Family J b I P) {W : Finset (Place I P m)} {p : ℕ} (hp : p ∈ support W) :
    p.Prime := by
  obtain ⟨a, _, i, j, rfl⟩ := mem_support.mp hp
  exact MinorTag.is_prime hf (a.1 j) i

private theorem dvd_product (hf : Family J b I P) (W : Finset (Place I P m)) :
    (∏ p ∈ support W, p) ∣ ∏ a ∈ W, total a.1 := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime hf hp) (prime hf hq)).mpr hpq)
  · intro p hp
    obtain ⟨a, ha, i, j, rfl⟩ := mem_support.mp hp
    exact ((Finset.dvd_prod_of_mem (fun l : ↥I => (a.1 j l).val) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun k => TagChoice.product (a.1 k)) (Finset.mem_univ j))).trans
      (Finset.dvd_prod_of_mem (fun e => total e.1) ha)

theorem bound (hf : Family J b I P) (W : Finset (Place I P m))
    (hR : 2*m*MinorBand.R J b I ≤ n) (hW : W.card ≤ 2*n) :
    (∏ p ∈ support W, p) ≤ 2^(n^2) := by
  let R := MinorBand.R J b I
  have hExp : W.card*(m*R) ≤ n^2 := calc
    _ ≤ (2*n)*(m*R) := Nat.mul_le_mul_right _ hW
    _ = n*(2*m*R) := by ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ hR
  calc
    _ ≤ ∏ a ∈ W, total a.1 :=
      Nat.le_of_dvd (Finset.prod_pos fun a _ => (MinorPieces.size hf a.1).1) (dvd_product hf W)
    _ ≤ ∏ _a ∈ W, (2:ℕ)^(m*R) :=
      Finset.prod_le_prod' fun a _ => (MinorPieces.size hf a.1).2
    _ = 2^(W.card*(m*R)) := by rw [Finset.prod_const, ← pow_mul, mul_comm (m*R) W.card]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp

theorem visits_bound {β : Type} {ℓ : ℕ} (hf : Family J b I P)
    (hR : 2*m*MinorBand.R J b I ≤ n) (hℓ : 2*(ℓ+1) ≤ n)
    (s t : β → Place I P m) (z : MinorWord.Word β ℓ × MinorWord.Word β ℓ) :
    (∏ p ∈ support (MinorVisits.visits s t z), p) ≤ 2^(n^2) :=
  bound hf _ hR ((MinorVisits.count s t z).trans (by omega))

end BPSW.MinorVisitedPrimes

#check @BPSW.MinorVisitedPrimes.support
#check @BPSW.MinorVisitedPrimes.mem_support
#check @BPSW.MinorVisitedPrimes.prime
#check @BPSW.MinorVisitedPrimes.bound
#check @BPSW.MinorVisitedPrimes.visits_bound
#print axioms BPSW.MinorVisitedPrimes.mem_support
#print axioms BPSW.MinorVisitedPrimes.prime
#print axioms BPSW.MinorVisitedPrimes.bound
#print axioms BPSW.MinorVisitedPrimes.visits_bound
