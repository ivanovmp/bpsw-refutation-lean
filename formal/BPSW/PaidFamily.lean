import BPSW.PaidPoint
import BPSW.PaidSeparate

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidModulus BPSW.PaidPoint BPSW.NegFifteenFullNeighbours

namespace BPSW.PaidFamily

structure Family (X : ℕ) where
  W : Finset ℕ
  S : Finset ℕ
  nonempty : W.Nonempty
  prime : Primes W
  signs : ∀ p ∈ W, 13 < p ∧ Residues p
  interval : ∀ p ∈ W, p+1 ≤ X ∧ X < 4*p
  compatible : ∀ p ∈ W, ∀ q ∈ W, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p-1 → ¬r ∣ q+1
  carries : ∀ r ∈ S, r.Prime ∧ 3 < r ∧ ∃ q ∈ W, r ∣ q+1
  simple : ∀ r ∈ S, ∀ q ∈ W, ¬r^2 ∣ q+1

variable {X r p : ℕ} (f : Family X)

def pred := (f.W.biUnion fun p => (p-1).primeFactors).erase 2
def succ := (f.W.biUnion fun p => (p+1).primeFactors).erase 2 \ f.S
def labels (p : ℕ) := (p+1).primeFactors ∩ f.S

theorem mem_pred : r ∈ pred f ↔ r ≠ 2 ∧ r.Prime ∧ ∃ p ∈ f.W, r ∣ p-1 := by
  rw [pred,Finset.mem_erase,Finset.mem_biUnion]
  constructor
  · rintro ⟨hl,p,hp,h⟩
    exact ⟨hl,Nat.prime_of_mem_primeFactors h,p,hp,Nat.dvd_of_mem_primeFactors h⟩
  · rintro ⟨hl,hr,p,hp,hd⟩
    have hh := (f.signs p hp).1
    exact ⟨hl,p,hp,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩

theorem mem_succ : r ∈ succ f ↔ r ≠ 2 ∧ r.Prime ∧ r ∉ f.S ∧ ∃ p ∈ f.W, r ∣ p+1 := by
  rw [succ,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨hl,p,hp,h⟩,hs⟩
    exact ⟨hl,Nat.prime_of_mem_primeFactors h,hs,p,hp,Nat.dvd_of_mem_primeFactors h⟩
  · rintro ⟨hl,hr,hs,p,hp,hd⟩
    exact ⟨⟨hl,p,hp,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩,hs⟩

def supports : Supports X where
  A := pred f
  B := succ f
  ha _ h := ((mem_pred f).mp h).2.1
  hb _ h := ((mem_succ f).mp h).2.1
  oddA h := ((mem_pred f).mp h).1 rfl
  oddB h := ((mem_succ f).mp h).1 rfl
  disj := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr hr'
    obtain ⟨h2,hprime,p,hp,hd⟩ := (mem_pred f).mp hr
    obtain ⟨_,_,_,q,hq,he⟩ := (mem_succ f).mp hr'
    exact f.compatible p hp q hq r hprime h2 hd he
  fixed := by
    obtain ⟨p,hp⟩ := f.nonempty
    obtain ⟨hl,_,h3,h5,h7,h11,h13⟩ := f.signs p hp
    have hn : 3 ∉ f.S := fun h => (Nat.lt_irrefl 3) (f.carries 3 h).2.1
    rw [mem_pred,mem_pred,mem_pred,mem_pred,mem_succ]
    exact ⟨⟨by decide,by decide,p,hp,by clear * - h5; omega⟩,⟨by decide,by decide,p,hp,by clear * - h7; omega⟩,
      ⟨by decide,by decide,p,hp,by clear * - h11; omega⟩,⟨by decide,by decide,p,hp,by clear * - h13; omega⟩,
      by decide,by decide,hn,p,hp,by clear * - h3; omega⟩
  large := by
    obtain ⟨p,hp⟩ := f.nonempty
    have hh := (f.signs p hp).1
    have he := (f.interval p hp).1
    omega

abbrev modulusD := d (supports f)

theorem covers (hp : p ∈ f.W) : Covers (supports f) p (labels f p) := by
  refine ⟨(f.signs p hp).2,(f.interval p hp).1,fun q hq h2 hd =>
    (mem_pred f).mpr ⟨h2,hq,p,hp,hd⟩,?_⟩
  intro q hq h2 hd
  by_cases hs : q ∈ f.S
  · exact .inr ⟨Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩,hs⟩,
      f.simple q hs p hp⟩
  · exact .inl ((mem_succ f).mpr ⟨h2,hq,hs,p,hp,hd⟩)

theorem high (hr : r ∈ f.S) : ¬r ∣ modulusD f := by
  obtain ⟨hpr,h3,q,hq,he⟩ := f.carries r hr
  apply hpr.coprime_iff_not_dvd.mp
  apply PaidModulus.coprime (supports f) hpr (by omega)
  · intro hn
    obtain ⟨h2,_,p,hp,hd⟩ := (mem_pred f).mp hn
    exact f.compatible p hp q hq r hpr h2 hd he
  · exact fun hn => ((mem_succ f).mp hn).2.2.1 hr

theorem avoids (hp : p.Prime) (ho : 2 ≠ p)
    (h : ∀ q ∈ f.W, ¬p ∣ q-1 ∧ ¬p ∣ q+1) :
    p.Coprime (modulusD f) ∧ p.Coprime (modulus f.S) := by
  constructor
  · apply PaidModulus.coprime (supports f) hp ho
    · intro hn
      obtain ⟨_,_,q,hq,hd⟩ := (mem_pred f).mp hn
      exact (h q hq).1 hd
    · intro hn
      obtain ⟨_,_,_,q,hq,hd⟩ := (mem_succ f).mp hn
      exact (h q hq).2 hd
  · apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hu,_,i,hi,hd⟩ := f.carries q hq
    exact (Nat.coprime_primes hp hu).mpr (by rintro rfl; exact (h i hi).2 hd)

theorem unit (hp : p ∈ f.W) : p.Coprime (modulusD f) ∧ p.Coprime (modulus f.S) := by
  obtain ⟨h13,hs⟩ := f.signs p hp
  exact avoids f (f.prime p hp) (by omega) fun q hq =>
    PaidSeparate.separate (f.prime p hp) hs (f.signs q hq).2
      ((f.interval q hq).1.trans_lt (f.interval p hp).2)

end BPSW.PaidFamily

#check @BPSW.PaidFamily.mem_pred
#check @BPSW.PaidFamily.mem_succ
#check @BPSW.PaidFamily.covers
#check @BPSW.PaidFamily.high
#check @BPSW.PaidFamily.avoids
#check @BPSW.PaidFamily.unit
#print axioms BPSW.PaidFamily.mem_pred
#print axioms BPSW.PaidFamily.mem_succ
#print axioms BPSW.PaidFamily.covers
#print axioms BPSW.PaidFamily.high
#print axioms BPSW.PaidFamily.avoids
#print axioms BPSW.PaidFamily.unit
