import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical

namespace BPSW.CutoffModulus

variable {n m E a p : ℕ}

def small (n : ℕ) := (Finset.Icc 1 (2^n)).filter Nat.Prime
def block (n m : ℕ) := small m \ small n
def modulus (E n : ℕ) := (∏ p ∈ small n, p)^E

theorem mem : p ∈ small n ↔ p.Prime ∧ p ≤ 2^n := by
  simp only [small,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem at_block (p : ℕ) (h : p ∈ block n m) :
    p.Prime ∧ 2^n < p ∧ p ≤ 2^m := by
  rw [block,Finset.mem_sdiff,mem,mem] at h
  exact ⟨h.1.1,lt_of_not_ge (fun hh => h.2 ⟨h.1.1,hh⟩),h.1.2⟩

theorem pos (E n : ℕ) : 0 < modulus E n :=
  pow_pos (Finset.prod_pos fun _ h => (mem.mp h).1.pos) _

theorem factors (he : 0 < E) (p : ℕ) (h : p ∈ (modulus E n).primeFactors) :
    p ≤ 2^n := by
  rw [modulus,Nat.primeFactors_pow _ he.ne',Nat.primeFactors_prod
    (fun _ h => (mem.mp h).1)] at h
  exact (mem.mp h).2

theorem split (E : ℕ) (h : n ≤ m) :
    modulus E m = modulus E n * (∏ p ∈ block n m, p)^E := by
  have hs : small n ⊆ small m := fun p hp => mem.mpr
    ⟨(mem.mp hp).1,(mem.mp hp).2.trans (Nat.pow_le_pow_right (by decide) h)⟩
  rw [modulus,modulus,block,← mul_pow,mul_comm,Finset.prod_sdiff hs]

theorem divides (E : ℕ) (h : n ≤ m) : modulus E n ∣ modulus E m := by
  rw [split E h]
  exact dvd_mul_right _ _

theorem covers (he : n ≤ E) (ha : 0 < a) (hu : a ≤ 2^n) : a ∣ modulus E n := by
  have hs : a.primeFactors ⊆ small n := by
    intro p hp
    obtain ⟨hh,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem.mpr ⟨hh,(Nat.le_of_dvd ha hd).trans hu⟩
  calc
    a = ∏ p ∈ a.primeFactors, p^a.factorization p :=
      (Nat.prod_primeFactors_pow_factorization ha.ne')
    _ ∣ ∏ p ∈ a.primeFactors, p^E := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow _ (le_trans ?_ he)
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      exact (Nat.pow_le_pow_left (mem.mp (hs hp)).1.two_le _).trans
        ((Nat.le_of_dvd ha (Nat.ordProj_dvd a p)).trans hu)
    _ ∣ modulus E n := by
      rw [modulus,← Finset.prod_pow]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hs

theorem big (he : n ≤ E) (hn : 1 ≤ n) : 1 < modulus E n := by
  have ht := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  rw [pow_one] at ht
  exact Nat.le_of_dvd (pos E n) (covers he (by decide : 0 < 2) ht)

end BPSW.CutoffModulus

#check @BPSW.CutoffModulus.mem
#check @BPSW.CutoffModulus.at_block
#check @BPSW.CutoffModulus.pos
#check @BPSW.CutoffModulus.factors
#check @BPSW.CutoffModulus.split
#check @BPSW.CutoffModulus.divides
#check @BPSW.CutoffModulus.covers
#check @BPSW.CutoffModulus.big
#print axioms BPSW.CutoffModulus.mem
#print axioms BPSW.CutoffModulus.at_block
#print axioms BPSW.CutoffModulus.pos
#print axioms BPSW.CutoffModulus.factors
#print axioms BPSW.CutoffModulus.split
#print axioms BPSW.CutoffModulus.divides
#print axioms BPSW.CutoffModulus.covers
#print axioms BPSW.CutoffModulus.big
