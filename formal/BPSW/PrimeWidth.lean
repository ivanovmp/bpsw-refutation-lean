import BPSW.MasterCrt

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PrimeWidth

/-- Only the primes below the cutoff contribute to the fixed prefactor. -/
theorem bound {F : Finset ℕ} (k : ℕ) (h : MasterCrt.Primes F) :
    ((2 : ℕ)^F.card)^k ≤ (2^k)^(2^k) * MasterCrt.modulus F := by
  let B : ℕ := 2^k
  let S := F.filter fun r => r < B
  let T := F.filter fun r => ¬r < B
  have hB : 1 ≤ B := by exact pow_pos (by decide : 0 < (2 : ℕ)) _
  have hCard : S.card ≤ B := by
    have hs : S ⊆ Finset.range B := fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    simpa only [Finset.card_range] using Finset.card_le_card hs
  have hCards : S.card + T.card = F.card := Finset.card_filter_add_card_filter_not _
  have hLarge : B^T.card ≤ modulus T := by
    calc
      _ = ∏ _r ∈ T, B := (Finset.prod_const B).symm
      _ ≤ _ := Finset.prod_le_prod' fun r hr => le_of_not_gt (Finset.mem_filter.mp hr).2
  have hSmall : 1 ≤ modulus S := Finset.prod_pos fun p hp => (h p (Finset.mem_filter.mp hp).1).pos
  have hProd : modulus S * modulus T = modulus F :=
    Finset.prod_filter_mul_prod_filter_not F (fun r => r < B) id
  calc
    _ = B^F.card := by
      change ((2 : ℕ)^F.card)^k = ((2 : ℕ)^k)^F.card
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = B^S.card * B^T.card := by rw [← pow_add, hCards]
    _ ≤ B^B * modulus T := Nat.mul_le_mul (Nat.pow_le_pow_right hB hCard) hLarge
    _ ≤ B^B * (modulus S * modulus T) := Nat.mul_le_mul_left _
      (by simpa only [one_mul] using Nat.mul_le_mul_right (modulus T) hSmall)
    _ = _ := by rw [hProd]

end BPSW.PrimeWidth

#check @BPSW.PrimeWidth.bound
#print axioms BPSW.PrimeWidth.bound
