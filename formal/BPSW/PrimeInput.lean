import BPSW.PrimePair
import BPSW.PoolOutput

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.NegFifteenFullNeighbours

namespace BPSW.PrimeInput

def low (Z : ℕ) := (Finset.Icc 3 Z).filter Nat.Prime
def mid (T Z : ℕ) := (low Z).filter fun r => T < r
def high (Z R : ℕ) := (Finset.Ioc Z R).filter Nat.Prime
def plus (Z i : ℕ) := (i+1).primeFactors ∩ low Z
def minus (Z i : ℕ) := (i-1).primeFactors ∩ low Z
def small (T Z i : ℕ) := (plus Z i ∪ minus Z i).filter fun r => r ≤ T
def medium (T Z i : ℕ) := mid T Z ∩ plus Z i
def large (Z R i : ℕ) := (i+1).primeFactors ∩ high Z R
noncomputable def prob (T r : ℕ) := if r ≤ T then (1:ℝ)/2 else (T:ℝ)/r

structure Supply (X T Z R : ℕ) where
  I : Finset ℕ
  nonempty : I.Nonempty
  prime : Primes I
  signs : ∀ i ∈ I, 13 < i ∧ Residues i
  interval : ∀ i ∈ I, i+1 ≤ X ∧ X < 4*i
  ht : 3 ≤ T
  hz : T ≤ Z
  smooth : ∀ i ∈ I, ∀ r : ℕ, r.Prime → r ∣ i-1 → r ≤ T
  cap : ∀ i ∈ I, ∀ r : ℕ, r.Prime → r ∣ i+1 → Z < r → r ≤ R
  simple : ∀ i ∈ I, ∀ r : ℕ, r.Prime → Z < r → ¬r^2 ∣ i+1

variable {X T Z R i r : ℕ}

theorem mem_low : r ∈ low Z ↔ r.Prime ∧ 3 ≤ r ∧ r ≤ Z := by
  simp only [low,Finset.mem_filter,Finset.mem_Icc]
  tauto

theorem mem_high : r ∈ high Z R ↔ r.Prime ∧ Z < r ∧ r ≤ R := by
  simp only [high,Finset.mem_filter,Finset.mem_Ioc]
  tauto

theorem apart (hi : 1 < i) (Z : ℕ) : Disjoint (minus Z i) (plus Z i) := by
  refine Finset.disjoint_left.mpr fun r hr hh => ?_
  have h := (mem_low.mp (Finset.mem_inter.mp hr).2).2.1
  have ha := Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hr).1
  have hb := Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hh).1
  have hc : r ∣ 2 := by
    rw [show 2 = (i+1)-(i-1) by omega]
    exact Nat.dvd_sub hb ha
  have := Nat.le_of_dvd (by decide : 0 < 2) hc
  omega

variable (s : Supply X T Z R)
include s

theorem pred (hi : i ∈ s.I) (hr : r ∈ minus Z i) : r ≤ T :=
  s.smooth _ hi _ (mem_low.mp (Finset.mem_inter.mp hr).2).1
    (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hr).1)

theorem split (hi : i ∈ s.I) :
    plus Z i ∪ minus Z i = small T Z i ∪ medium T Z i := by
  ext r
  simp only [small,medium,mid,Finset.mem_union,Finset.mem_filter,Finset.mem_inter]
  by_cases h : r ≤ T
  · simp [h,not_lt.mpr h]
  · have hh : r ∉ minus Z i := fun e => h (pred s hi e)
    have hu : r ∈ plus Z i → r ∈ low Z := fun e => (Finset.mem_inter.mp e).2
    simp [h,hh,lt_of_not_ge h,and_iff_right_of_imp hu]

theorem mass (hi : i ∈ s.I) :
    PoolSigns.mass (prob T) (plus Z i) (minus Z i) =
      (1/2:ℝ)^(small T Z i).card * ((T:ℝ)^(medium T Z i).card / modulus (medium T Z i)) := by
  have ha : (∏ r ∈ minus Z i, (1-prob T r)) = ∏ r ∈ minus Z i, prob T r := by
    refine Finset.prod_congr rfl fun r h => ?_
    rw [prob,if_pos (pred s hi h)]
    norm_num
  have hh := (s.signs i hi).1
  have hd : Disjoint (small T Z i) (medium T Z i) := by
    exact Finset.disjoint_left.mpr fun r h he =>
      (not_lt.mpr (Finset.mem_filter.mp h).2) (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
  rw [PoolSigns.mass,ha,← Finset.prod_union (apart (by omega : 1 < i) Z).symm,
    split s hi,Finset.prod_union hd]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun _ h => if_pos (Finset.mem_filter.mp h).2
  · have he : (∏ r ∈ medium T Z i, prob T r) = ∏ r ∈ medium T Z i, (T:ℝ)/r :=
      Finset.prod_congr rfl fun _ h =>
        if_neg (not_le.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
    rw [he,Finset.prod_div_distrib,Finset.prod_const,modulus,Nat.cast_prod]

end BPSW.PrimeInput

#check @BPSW.PrimeInput.mem_low
#check @BPSW.PrimeInput.mem_high
#check @BPSW.PrimeInput.apart
#check @BPSW.PrimeInput.pred
#check @BPSW.PrimeInput.split
#check @BPSW.PrimeInput.mass
#print axioms BPSW.PrimeInput.mem_low
#print axioms BPSW.PrimeInput.mem_high
#print axioms BPSW.PrimeInput.apart
#print axioms BPSW.PrimeInput.pred
#print axioms BPSW.PrimeInput.split
#print axioms BPSW.PrimeInput.mass
