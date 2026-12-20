import BPSW.MarkLoss
import Mathlib.RingTheory.Coprime.Lemmas

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagChoice


abbrev Tags (I : Finset ℕ) (P : ℕ → Finset ℕ) := (i : ↥I) → ↥(P i.val)
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {z : ℕ}

def product (f : Tags I P) := ∏ i : ↥I, (f i).val

def extend (f : Tags I P) (i : ℕ) := if h : i ∈ I then (f ⟨i,h⟩).val else 1

theorem extend_mem (f : Tags I P) (i : ℕ) (hi : i ∈ I) : extend f i ∈ P i := by
  rw [extend,dif_pos hi]
  exact (f ⟨i,hi⟩).property

theorem extend_prod (f : Tags I P) : (∏ i ∈ I, extend f i) = product f := by
  rw [← Finset.prod_attach,product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [extend,dif_pos i.property]

theorem positive (hp : ∀ i ∈ I, Primes (P i)) (f : Tags I P) : 0 < product f :=
  Finset.prod_pos fun i _ => (hp i i.property _ (f i).property).pos

private theorem eq_idx (hd : Set.PairwiseDisjoint (I : Set ℕ) P) (f g : Tags I P)
    {i j : ↥I} (he : (f i).val = (g j).val) : i = j := by
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (hd i.property j.property hn)
    (f i).property (he.symm ▸ (g j).property)

theorem dvd_iff (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (f : Tags I P) : product f ∣ z ↔ ∀ i, (f i).val ∣ z := by
  constructor
  · intro h i
    exact (Finset.dvd_prod_of_mem (fun j => (f j).val) (Finset.mem_univ i)).trans h
  intro h
  apply Int.natCast_dvd_natCast.mp
  rw [product,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hn
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hp _ i.property _ (f i).property)
      (hp _ j.property _ (f j).property)).mpr fun he => hn (eq_idx hd f f he))
  · exact fun i _ => Int.natCast_dvd_natCast.mpr (h i)

theorem injective (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P) :
    Function.Injective (product (I := I) (P := P)) := by
  intro f g h
  funext i
  have ht := hp _ i.property _ (f i).property
  have hdiv := (dvd_iff hp hd f).mp (dvd_of_eq h) i
  obtain ⟨j,_,hj⟩ := (ht.prime.dvd_finsetProd_iff (fun j => (g j).val)).mp hdiv
  have he := ((Nat.dvd_prime (hp _ j.property _ (g j).property)).mp hj).resolve_left ht.ne_one
  obtain rfl := eq_idx hd f g he
  exact Subtype.ext he

end BPSW.TagChoice

#check @BPSW.TagChoice.extend_mem
#check @BPSW.TagChoice.extend_prod
#check @BPSW.TagChoice.positive
#check @BPSW.TagChoice.dvd_iff
#check @BPSW.TagChoice.injective
#print axioms BPSW.TagChoice.extend_mem
#print axioms BPSW.TagChoice.extend_prod
#print axioms BPSW.TagChoice.positive
#print axioms BPSW.TagChoice.dvd_iff
#print axioms BPSW.TagChoice.injective
