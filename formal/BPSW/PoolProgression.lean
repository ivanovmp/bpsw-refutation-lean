import BPSW.MasterCrt
import Mathlib.Data.Nat.ModEq

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PoolProgression

/-- Adding the reference point leaves at most one point per quotient. -/
theorem count {I : Finset ℕ} {i X m : ℕ} (hm : 0 < m) (hi : i ≤ X)
    (h : ∀ j ∈ I, j ≠ i ∧ j ≤ X ∧ Nat.ModEq m j i) :
    I.card * m ≤ X := by
  have hiI : i ∉ I := fun hiI => (h i hiI).1 rfl
  have hAll (j : ℕ) (hj : j ∈ insert i I) : j ≤ X ∧ Nat.ModEq m j i := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨hi,Nat.ModEq.refl _⟩
    · exact (h j hj).2
  have hCard : (insert i I).card ≤ (Finset.range (X/m+1)).card := by
    apply Finset.card_le_card_of_injOn (fun j => j/m)
    · intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hAll j hj).1))
    · intro j hj k hk he
      exact (Nat.modEq_iff_eq_of_div_eq he).mp ((hAll j hj).2.trans (hAll k hk).2.symm)
  rw [Finset.card_insert_of_notMem hiI, Finset.card_range] at hCard
  exact (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_succ_le_succ hCard)

private theorem modEq_modulus {S : Finset ℕ} {i j : ℕ} (hp : Primes S)
    (h : ∀ r ∈ S, Nat.ModEq r j i) : Nat.ModEq (modulus S) j i := by
  induction S using Finset.induction_on with
  | empty => simpa [modulus] using (@Nat.modEq_one j i)
  | @insert p S hps ih =>
    have hp' : p.Prime := hp p (Finset.mem_insert_self _ _)
    have hS : Primes S := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (modulus S) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp' (hS q hq)).mpr (fun he => hps (he.symm ▸ hq))
    change Nat.ModEq (∏ q ∈ insert p S, q) j i
    rw [Finset.prod_insert hps]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨h p (Finset.mem_insert_self _ _), ih hS (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

theorem crt {F H : Finset ℕ} {i j : ℕ} (hf : MasterCrt.Primes F) (hh : MasterCrt.Primes H)
    (hd : Disjoint F H) (h : ∀ r ∈ F ∪ H, Nat.ModEq r j i) :
    Nat.ModEq (MasterCrt.modulus F * MasterCrt.modulus H) j i := by
  have hUnion : Primes (F ∪ H) := fun p hp =>
    (Finset.mem_union.mp hp).elim (hf p) (hh p)
  have he : modulus (F ∪ H) = modulus F * modulus H := Finset.prod_union hd
  rw [← he]
  exact modEq_modulus hUnion h

end BPSW.PoolProgression

#check @BPSW.PoolProgression.count
#check @BPSW.PoolProgression.crt
#print axioms BPSW.PoolProgression.count
#print axioms BPSW.PoolProgression.crt
