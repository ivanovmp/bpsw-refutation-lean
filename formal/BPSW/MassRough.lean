import BPSW.MassSqueeze
import BPSW.SieveSquares
import Mathlib.Data.Nat.Squarefree

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic

namespace BPSW.MassRough

open BPSW.MassBox

def small (z : ℕ) := (Finset.Icc 1 z).filter Nat.Prime
def rough (n z : ℕ) :=
  (Finset.Ioc n (2*n)).filter fun i => Disjoint (small z) i.primeFactors
noncomputable def bad (n z : ℕ) := (rough n z).filter fun i => ¬ Squarefree i

variable {n z t i : ℕ}

theorem prime_subset (hz : z ≤ n) : primes n ⊆ rough n z := by
  intro p hp
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
  rw [rough,Finset.mem_filter,hp.primeFactors]
  refine ⟨hi,Finset.disjoint_left.mpr ?_⟩
  intro q hq h
  obtain rfl := Finset.mem_singleton.mp h
  exact (not_le.mpr (Finset.mem_Ioc.mp hi).1)
    ((Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2.trans hz)

theorem subset (ht : t ≤ z) : rough n z ⊆ rough n t := by
  intro i hi
  obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,hd.mono_left ?_⟩
  intro p hp
  obtain ⟨he,hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans ht⟩,hp⟩

theorem square (n : ℕ) (hz : 2 ≤ z) :
    ((bad n z).card:ℝ) ≤ 2*((↑(2*n+1:ℕ):ℝ)+1)/z := by
  let T := Finset.Ioc 1 (2*n+1)
  have ht := SieveSquares.bound T z (2*n+1) hz (fun _ hi => Finset.mem_Ioc.mp hi)
  apply le_trans _ ht
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun i => i+1)
  · intro i hi
    obtain ⟨hu,hh⟩ := Finset.mem_filter.mp hi
    obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hu
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hu
    rw [Nat.squarefree_iff_prime_squarefree] at hh
    push Not at hh
    obtain ⟨p,hp,h⟩ := hh
    have hu : z < p := by
      by_contra! hle
      exact Finset.disjoint_left.mp hd
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hle⟩,hp⟩)
        (Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right _ _).trans h,by omega⟩)
    change i+1 ∈ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,p,hp,hu,?_⟩
    rw [sq,show (i+1)^2-1 = i*(i+2) by
      rw [show (i+1)^2 = i*(i+2)+1 by ring,Nat.add_sub_cancel]]
    exact dvd_mul_of_dvd_left h _
  · intro a _ b _ he
    exact Nat.add_right_cancel he

theorem bound {G w : ℕ → ℝ} {M : ℝ} (hz : 2 ≤ z) (ht : t ≤ z)
    (hw : ∀ i ∈ rough n t, 0 ≤ w i) (hM : 0 ≤ M) (hu : ∀ i ∈ rough n z, w i ≤ M)
    (hg : ∀ i ∈ rough n t \ primes n, 0 ≤ G i)
    (h1 : ∀ i ∈ rough n z \ primes n, Squarefree i → G i = 1) :
    (∑ i ∈ rough n z \ primes n, w i) ≤
      (∑ i ∈ rough n t \ primes n, G i*w i) + (2*((↑(2*n+1:ℕ):ℝ)+1)/z)*M := by
  have hs : rough n z \ primes n ⊆ rough n t \ primes n :=
    Finset.sdiff_subset_sdiff (subset ht) Finset.Subset.rfl
  calc
    _ ≤ ∑ i ∈ rough n z \ primes n, (G i*w i + if ¬Squarefree i then M else 0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h : Squarefree i
      · simp [h,h1 i hi h]
      rw [if_pos h]
      exact (hu i (Finset.mem_sdiff.mp hi).1).trans
        (le_add_of_nonneg_left (mul_nonneg (hg i (hs hi)) (hw i (Finset.mem_sdiff.mp (hs hi)).1)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i hi _ =>
        mul_nonneg (hg i hi) (hw i (Finset.mem_sdiff.mp hi).1)))
        (mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
          (square n hz)) hM)
      intro i hi
      obtain ⟨hs,ho⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1,ho⟩

end BPSW.MassRough

#check @BPSW.MassRough.prime_subset
#check @BPSW.MassRough.subset
#check @BPSW.MassRough.square
#check @BPSW.MassRough.bound
#print axioms BPSW.MassRough.prime_subset
#print axioms BPSW.MassRough.subset
#print axioms BPSW.MassRough.square
#print axioms BPSW.MassRough.bound
