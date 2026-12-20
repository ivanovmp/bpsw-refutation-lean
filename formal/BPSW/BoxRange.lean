import BPSW.BoxWeight

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight BPSW.PrimeInput BPSW.NegFifteenFullNeighbours

namespace BPSW.BoxRange

structure Data (x T Y Z z B H K : ℕ) where
  A : Finset ℕ
  k : ℕ
  C : ℕ
  L : ℕ
  hp : Primes A
  lo : ∀ q ∈ A, L ≤ q
  hi : ∀ q ∈ A, q ≤ T
  hl : 1 < L
  cap : x < L^(C+1)
  hc : 0 < C
  hx : x ≤ L^k*T
  ht : 3 ≤ T
  hy : T ≤ Y
  hz : Y ≤ Z
  hs : Z ≤ z
  hb : 1 < B
  hk : x+1 ≤ H*T^K
  room : 13 ≤ x/2
  small : z ≤ x/2

noncomputable def primes (x : ℕ) :=
  (Finset.Ioc (x/2) x).filter fun i => i.Prime ∧ Residues i

variable {x T Y Z z B H K : ℕ}

theorem mem {i : ℕ} : i ∈ primes x ↔ x/2 < i ∧ i ≤ x ∧ i.Prime ∧ Residues i := by
  simp only [primes,Finset.mem_filter,Finset.mem_Ioc,and_assoc]

variable (b : Data x T Y Z z B H K)

noncomputable def source : ScoreRaw.Source (x+1) T Z B H K (mid 3 z) (mid T Y) where
  I := primes x
  F := Finset.Icc 1 x
  w := weight b.A b.k
  V := (b.C:ℝ)^b.k
  ht := b.ht
  hz := b.hy.trans b.hz
  hx := b.hs.trans (b.small.trans (by omega))
  hb := b.hb
  hk := b.hk
  prime _ hi := (mem.mp hi).2.2.1
  signs _ hi := ⟨b.room.trans_lt (mem.mp hi).1,(mem.mp hi).2.2.2⟩
  interval i hi := by
    obtain ⟨lo,up,_⟩ := mem.mp hi
    omega
  small i hi _ hq := (((ScoreBand.band le_rfl).mp hq).2.2.trans b.small).trans_lt (mem.mp hi).1
  hp := (ScoreBand.start z).1
  hr := by
    intro q hq
    obtain ⟨hp,lo,up⟩ := (ScoreBand.band b.ht).mp hq
    exact (ScoreBand.band b.ht).mpr ⟨hp,lo,up.trans b.hz⟩
  pred i hi := by
    obtain ⟨lo,up,_⟩ := mem.mp hi
    have := b.room
    exact Finset.mem_Icc.mpr (by omega)
  pos _ _ := Nat.cast_nonneg _
  cap _ hu := BoxWeight.cap b.hp b.lo b.hl b.cap (Finset.mem_Icc.mp hu).1
    (Finset.mem_Icc.mp hu).2 _
  smooth _ hu := BoxWeight.support b.hp b.lo b.hi b.hx (Finset.mem_Icc.mp hu).1
    (Finset.mem_Icc.mp hu).2

theorem positive : 0 < (source b).V := pow_pos (Nat.cast_pos.mpr b.hc) _

end BPSW.BoxRange

#check @BPSW.BoxRange.mem
#check @BPSW.BoxRange.source
#check @BPSW.BoxRange.positive
#print axioms BPSW.BoxRange.mem
#print axioms BPSW.BoxRange.source
#print axioms BPSW.BoxRange.positive
