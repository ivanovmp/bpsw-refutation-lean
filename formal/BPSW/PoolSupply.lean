import BPSW.PoolSelect
import BPSW.PoolReady

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolClass BPSW.PoolSelect BPSW.PoolTrim
open BPSW.NegFifteenFullNeighbours BPSW.PaidFamily

namespace BPSW.PoolSupply

structure Source (X : ℕ) (d : Draw) where
  A : Finset ℕ
  S : Finset ℕ
  prime : Primes d.I
  signs : ∀ i ∈ d.I, 13 < i ∧ Residues i
  interval : ∀ i ∈ d.I, i+1 ≤ X ∧ X < 4*i
  high : ∀ r ∈ S, 3 < r
  simple : ∀ r ∈ S, ∀ i ∈ d.I, ¬r^2 ∣ i+1
  low : ∀ i ∈ d.I, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ i-1 →
    r ∈ A ∧ r ∈ d.V i ∧ r ∉ S
  other : ∀ i ∈ d.I, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ i+1 → r ∉ S →
    r ∈ A ∪ d.B ∧ r ∈ d.U i

variable {X : ℕ} {d : Draw} (s : Source X d) {a : Finset ℕ}

def w (i : ℕ) := (i+1).primeFactors ∩ s.S

theorem sub {d : Draw} (a : Finset ℕ) : hits d a ⊆ d.I :=
  fun _ h => ((PoolClass.mem d).mp h).1

noncomputable def family (hn : (hits d a).Nonempty) : Family X where
  W := hits d a
  S := (hits d a).biUnion (w s)
  nonempty := hn
  prime i hi := s.prime i (sub a hi)
  signs i hi := s.signs i (sub a hi)
  interval i hi := s.interval i (sub a hi)
  compatible := by
    intro i hi j hj r hp h2 hl hr
    obtain ⟨_,hv,he⟩ := s.low i (sub a hi) r hp h2 hl
    have hu := (s.other j (sub a hj) r hp h2 hr he).2
    exact Finset.disjoint_left.mp ((PoolClass.mem d).mp hi).2.2 hv
      (((PoolClass.mem d).mp hj).2.1 hu)
  carries := by
    intro r hr
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hp,hS⟩ := Finset.mem_inter.mp he
    exact ⟨Nat.prime_of_mem_primeFactors hp,s.high r hS,i,hi,Nat.dvd_of_mem_primeFactors hp⟩
  simple := by
    intro r hr i hi
    obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp hr
    exact s.simple r (Finset.mem_inter.mp he).2 i (sub a hi)

variable (hn : (hits d a).Nonempty)

theorem high : (family s hn).S ⊆ s.S := by
  intro r hr
  obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp hr
  exact (Finset.mem_inter.mp he).2

theorem eq {i : ℕ} (hi : i ∈ hits d a) : labels (family s hn) i = w s i := by
  ext r
  constructor
  · intro h
    obtain ⟨hp,hS⟩ := Finset.mem_inter.mp h
    exact Finset.mem_inter.mpr ⟨hp,high s hn hS⟩
  · intro h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,
      Finset.mem_biUnion.mpr ⟨i,hi,h⟩⟩

theorem paid : PoolRestrict.paid (family s hn) ⊆ s.A ∪ (d.B ∩ a) := by
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨h2,hp,i,hi,hd⟩ := (mem_pred _).mp h
    exact Finset.mem_union_left _ (s.low i (sub a hi) r hp h2 hd).1
  · obtain ⟨h2,hp,hS,i,hi,hd⟩ := (mem_succ _).mp h
    have hh : r ∉ s.S := fun he => hS (Finset.mem_biUnion.mpr ⟨i,hi,
      Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,he⟩⟩)
    obtain ⟨hAB,hu⟩ := s.other i (sub a hi) r hp h2 hd hh
    rcases Finset.mem_union.mp hAB with ha|hb
    · exact Finset.mem_union_left _ ha
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,
      ((PoolClass.mem d).mp hi).2.1 hu⟩)

theorem pair :
    weight (family s hn).W (labels (family s hn)) = weight (hits d a) (w s) ∧
    PoolCoins.energy (family s hn).W (labels (family s hn)) =
      PoolCoins.energy (hits d a) (w s) := by
  constructor
  · unfold weight row common
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [eq s hn hi,eq s hn hj]
  · unfold PoolCoins.energy
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [eq s hn hi,eq s hn hj]

end BPSW.PoolSupply

#check @BPSW.PoolSupply.sub
#check @BPSW.PoolSupply.family
#check @BPSW.PoolSupply.high
#check @BPSW.PoolSupply.eq
#check @BPSW.PoolSupply.paid
#check @BPSW.PoolSupply.pair
#print axioms BPSW.PoolSupply.sub
#print axioms BPSW.PoolSupply.family
#print axioms BPSW.PoolSupply.high
#print axioms BPSW.PoolSupply.eq
#print axioms BPSW.PoolSupply.paid
#print axioms BPSW.PoolSupply.pair
