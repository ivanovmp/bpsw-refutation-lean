import BPSW.PaidSigns
import BPSW.PaidExponent
import BPSW.NegFifteenProduct

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidBlock BPSW.NegFifteenFullNeighbours BPSW.NegFifteenProduct

namespace BPSW.PaidModulus

structure Supports (X : ℕ) where
  A : Finset ℕ
  B : Finset ℕ
  ha : Primes A
  hb : Primes B
  oddA : 2 ∉ A
  oddB : 2 ∉ B
  disj : Disjoint A B
  fixed : 5 ∈ A ∧ 7 ∈ A ∧ 11 ∈ A ∧ 13 ∈ A ∧ 3 ∈ B
  large : 13 ≤ X

variable {X p E : ℕ} (s : Supports X)

abbrev left := block X s.A
abbrev right := block X s.B
def d := 8 * left s * right s

theorem positive : 0 < d s :=
  Nat.mul_pos (Nat.mul_pos (by decide) (pos X s.ha)) (pos X s.hb)

theorem size : d s ≤ 8*X^(s.A.card+s.B.card) := by
  have hx : 0 < X := lt_of_lt_of_le (by decide) s.large
  rw [pow_add,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (PaidBlock.size hx _)) (PaidBlock.size hx _)

theorem coprime (hp : p.Prime) (ho : 2 ≠ p) (ha : p ∉ s.A) (hb : p ∉ s.B) :
    p.Coprime (d s) := by
  have h8 : p.Coprime 8 := ((Nat.coprime_primes Nat.prime_two hp).mpr ho).symm.pow_right 3
  exact (h8.mul_right (PaidBlock.coprime s.ha hp ha X)).mul_right
    (PaidBlock.coprime s.hb hp hb X)

theorem fixed : 5*7*11*13 ∣ left s ∧ 3 ∣ right s := by
  obtain ⟨h5,h7,h11,h13,h3⟩ := s.fixed
  have hx := s.large
  have h1 : 5*7 ∣ left s := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    (contains (by decide) h5 (by omega)) (contains (by decide) h7 (by omega))
  have h2 : 5*7*11 ∣ left s := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    h1 (contains (by decide) h11 (by omega))
  exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 (contains (by decide) h13 hx),
    contains (by decide) h3 (by omega)⟩

theorem small : 8*3*5*7*11*13 ∣ d s :=
  (show 8*3*5*7*11*13 = 8*(5*7*11*13)*3 by decide).symm ▸
    mul_dvd_mul (mul_dvd_mul (dvd_refl 8) (fixed s).1) (fixed s).2

theorem target : ∃ t : ℕ, Residues t ∧ t^2 ≡ 1 [MOD d s] ∧
    t ≡ 1 [MOD 4*left s] ∧ 2*right s ∣ t+1 :=
  PaidSigns.target (odd s.ha s.oddA X) (odd s.hb s.oddB X)
    (disjoint s.ha s.hb s.disj X) (fixed s).1 (fixed s).2

theorem power (he : 0 < E) (h4 : 4 ∣ E)
    (ht : ∀ q ∈ s.A ∪ s.B, 2^(q-1).factorization 2 ∣ E) :
    2^(Monoid.exponent (ZMod (d s))ˣ).factorization 2 ∣ E := by
  letI : NeZero (d s) := ⟨(positive s).ne'⟩
  have hc : Nat.Coprime 8 (left s) := (odd s.ha s.oddA X).coprime_two_left.pow_left 3
  have hc' : Nat.Coprime 8 (right s) := (odd s.hb s.oddB X).coprime_two_left.pow_left 3
  have h8 : PaidExponent.Kills 8 E :=
    PaidExponent.totient (by decide : Odd (1:ℕ))
      (by rw [mul_one,show Nat.totient 8 = 4 by decide]; exact h4)
  exact PaidExponent.exponent he (PaidExponent.mul
    (PaidExponent.mul h8 (PaidExponent.supported X s.ha s.oddA
      (fun p hp => ht p (Finset.mem_union_left _ hp))) hc)
    (PaidExponent.supported X s.hb s.oddB (fun p hp => ht p (Finset.mem_union_right _ hp)))
    (hc'.mul_left (disjoint s.ha s.hb s.disj X)))

end BPSW.PaidModulus

#check @BPSW.PaidModulus.positive
#check @BPSW.PaidModulus.size
#check @BPSW.PaidModulus.coprime
#check @BPSW.PaidModulus.fixed
#check @BPSW.PaidModulus.small
#check @BPSW.PaidModulus.target
#check @BPSW.PaidModulus.power
#print axioms BPSW.PaidModulus.positive
#print axioms BPSW.PaidModulus.size
#print axioms BPSW.PaidModulus.coprime
#print axioms BPSW.PaidModulus.fixed
#print axioms BPSW.PaidModulus.small
#print axioms BPSW.PaidModulus.target
#print axioms BPSW.PaidModulus.power
