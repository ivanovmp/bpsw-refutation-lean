import BPSW.PrimeSpread
import BPSW.PrimeConfig

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimeInput BPSW.PrimeDraw

namespace BPSW.PrimeProduct

variable {X T Z R i : ℕ}

theorem pos (Z R i : ℕ) : 0 < modulus (large Z R i) :=
  Finset.prod_pos fun _ h => (mem_high.mp (Finset.mem_inter.mp h).2).1.pos

theorem divides (T Z R i : ℕ) :
    modulus (medium T Z i) * modulus (large Z R i) ∣ i+1 := by
  have hd : Disjoint (medium T Z i) (large Z R i) := by
    refine Finset.disjoint_left.mpr fun r hr hu => ?_
    have hl := (mem_low.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).1).2.2
    exact (not_lt.mpr hl) (mem_high.mp (Finset.mem_inter.mp hu).2).2.1
  have hs : medium T Z i ∪ large Z R i ⊆ (i+1).primeFactors :=
    Finset.union_subset (Finset.inter_subset_right.trans Finset.inter_subset_left)
      Finset.inter_subset_left
  rw [modulus,modulus,← Finset.prod_union hd]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)

theorem power (T Z i : ℕ) : T^(medium T Z i).card ≤ modulus (medium T Z i) := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod' fun r hr =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2.le

structure Window (u : Supply X T Z X) (A H : ℕ) : Prop where
  single : ∀ i ∈ u.I, modulus (medium T Z i) ≤ A * T^(medium T Z i).card
  joint : ∀ i ∈ u.I, modulus (medium T Z i) * modulus (large Z X i) ≤
    H * T^(medium T Z i).card

variable {u : Supply X T Z X} {A H K : ℕ}

theorem window (hm : ∀ i ∈ u.I, modulus (medium T Z i) ≤ A)
    (hk : ∀ i ∈ u.I, K ≤ (medium T Z i).card) (hx : X ≤ H*T^K) :
    Window u A H := by
  have hp := (by decide : 0 < 3).trans_le u.ht
  refine ⟨fun i hi => (hm i hi).trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
  intro i hi
  exact (Nat.le_of_dvd (by omega : 0 < i+1) (divides T Z X i)).trans
    ((u.interval i hi).1.trans (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (hk i hi)))))

theorem cap (h : Window u A H) (hi : i ∈ u.I) : modulus (large Z X i) ≤ H := by
  have hp := (by decide : 0 < 3).trans_le u.ht
  have hh := (Nat.mul_le_mul_right _ (power T Z i)).trans (h.joint i hi)
  rw [mul_comm H] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

theorem shrink {U : Finset ℕ} (hU : U ⊆ u.I)
    (hn : ∀ i ∈ U, modulus (large Z X i) ≤ R) (hi : i ∈ U)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ i+1) (hl : Z < r) : r ≤ R := by
  have hu := (Nat.le_of_dvd (by omega : 0 < i+1) hd).trans (u.interval i (hU hi)).1
  have hm : r ∈ large Z X i := Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,mem_high.mpr ⟨hr,hl,hu⟩⟩
  exact (Nat.le_of_dvd (pos Z X i) (Finset.dvd_prod_of_mem id hm)).trans (hn i hi)

def restrict (u : Supply X T Z X) {U : Finset ℕ} (hU : U ⊆ u.I)
    (hu : U.Nonempty) (hn : ∀ i ∈ U, modulus (large Z X i) ≤ R) : Supply X T Z R where
  I := U
  nonempty := hu
  prime i hi := u.prime i (hU hi)
  signs i hi := u.signs i (hU hi)
  interval i hi := u.interval i (hU hi)
  ht := u.ht
  hz := u.hz
  smooth i hi := u.smooth i (hU hi)
  cap _ hi _ hr hd hl := shrink hU hn hi hr hd hl
  simple i hi := u.simple i (hU hi)

theorem sub (hr : R ≤ X) (Z i : ℕ) :
    modulus (large Z R i) ≤ modulus (large Z X i) := by
  have hh : large Z R i ⊆ large Z X i := by
    intro r h
    obtain ⟨hl,hu⟩ := Finset.mem_inter.mp h
    obtain ⟨hp,he,hx⟩ := mem_high.mp hu
    exact Finset.mem_inter.mpr ⟨hl,mem_high.mpr ⟨hp,he,hx.trans hr⟩⟩
  exact Nat.le_of_dvd (pos Z X i) (Finset.prod_dvd_prod_of_subset _ _ _ hh)

end BPSW.PrimeProduct

#check @BPSW.PrimeProduct.pos
#check @BPSW.PrimeProduct.divides
#check @BPSW.PrimeProduct.power
#check @BPSW.PrimeProduct.window
#check @BPSW.PrimeProduct.cap
#check @BPSW.PrimeProduct.shrink
#check @BPSW.PrimeProduct.restrict
#check @BPSW.PrimeProduct.sub
#print axioms BPSW.PrimeProduct.pos
#print axioms BPSW.PrimeProduct.divides
#print axioms BPSW.PrimeProduct.power
#print axioms BPSW.PrimeProduct.window
#print axioms BPSW.PrimeProduct.cap
#print axioms BPSW.PrimeProduct.shrink
#print axioms BPSW.PrimeProduct.restrict
#print axioms BPSW.PrimeProduct.sub
