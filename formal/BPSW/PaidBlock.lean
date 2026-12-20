import BPSW.MasterCrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PaidBlock

def block (X : ℕ) (S : Finset ℕ) := ∏ p ∈ S, p ^ Nat.log p X

variable {A B : Finset ℕ} {X n p : ℕ}

theorem pos (X : ℕ) (h : Primes A) : 0 < block X A :=
  Finset.prod_pos fun p hp => pow_pos (h p hp).pos _

theorem size (h : 0 < X) (A : Finset ℕ) : block X A ≤ X ^ A.card :=
  (Finset.prod_le_prod' (s := A) (f := fun p => p ^ Nat.log p X) (g := fun _ => X)
    fun p _ => Nat.pow_log_le_self p h.ne').trans_eq (Finset.prod_const _)

theorem coprime (h : Primes A) (hp : p.Prime) (ha : p ∉ A) (X : ℕ) :
    p.Coprime (block X A) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact ((Nat.coprime_primes hp (h q hq)).mpr (by rintro rfl; contradiction)).pow_right _

theorem disjoint (ha : Primes A) (hb : Primes B) (hd : Disjoint A B) (X : ℕ) :
    (block X A).Coprime (block X B) :=
  Nat.coprime_prod_left_iff.mpr fun p hp =>
    (coprime hb (ha p hp) (Finset.disjoint_left.mp hd hp) X).pow_left _

theorem odd (h : Primes A) (h2 : 2 ∉ A) (X : ℕ) : Odd (block X A) :=
  Nat.odd_iff.mpr (by
    have hh := Nat.prime_two.coprime_iff_not_dvd.mp (coprime h Nat.prime_two h2 X)
    omega)

theorem contains (hp : p.Prime) (ha : p ∈ A) (hu : p ≤ X) : p ∣ block X A := by
  have hh : 1 ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt (by simpa using hu)
  exact (dvd_pow_self p (by omega : Nat.log p X ≠ 0)).trans
    (Finset.dvd_prod_of_mem (fun p => p^Nat.log p X) ha)

theorem absorbs (hn : 0 < n) (hu : n ≤ X) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ A) :
    n ∣ block X A := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp
  have he := h p hp ((dvd_pow_self p hk.ne').trans hd)
  have hh := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn hd).trans hu)
  exact (pow_dvd_pow p hh).trans (Finset.dvd_prod_of_mem (fun p => p^Nat.log p X) he)

end BPSW.PaidBlock

#check @BPSW.PaidBlock.pos
#check @BPSW.PaidBlock.size
#check @BPSW.PaidBlock.coprime
#check @BPSW.PaidBlock.disjoint
#check @BPSW.PaidBlock.odd
#check @BPSW.PaidBlock.contains
#check @BPSW.PaidBlock.absorbs
#print axioms BPSW.PaidBlock.pos
#print axioms BPSW.PaidBlock.size
#print axioms BPSW.PaidBlock.coprime
#print axioms BPSW.PaidBlock.disjoint
#print axioms BPSW.PaidBlock.odd
#print axioms BPSW.PaidBlock.contains
#print axioms BPSW.PaidBlock.absorbs
