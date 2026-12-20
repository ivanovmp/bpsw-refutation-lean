import BPSW.PaidModulus

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidBlock BPSW.PaidModulus
open BPSW.NegFifteenFullNeighbours BPSW.NegFifteenProduct

namespace BPSW.PaidPoint

variable {X n p t : ℕ} {S B : Finset ℕ} {s : Supports X}

/-- A label list may be a superset of the unpaid primes actually needed. -/
theorem split (hn : 0 < n) (hu : n ≤ X)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ B ∨ q ∈ S ∧ ¬q^2 ∣ n) :
    ∃ m r : ℕ, n = m*r ∧ m ∣ block X B ∧ r ∣ modulus S ∧ m.Coprime r := by
  let T := n.primeFactors \ B
  have ht (q : ℕ) (hq : q ∈ T) : q.Prime ∧ q ∈ S ∧ ¬q^2 ∣ n := by
    obtain ⟨he,hb⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp he
    exact ⟨hp,(h q hp hd).resolve_left hb⟩
  have hd : modulus T ∣ n := (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x)
    (Finset.sdiff_subset : T ⊆ n.primeFactors)).trans (Nat.prod_primeFactors_dvd n)
  obtain ⟨m,hm⟩ := hd
  rw [mul_comm] at hm
  have hc (q) (hq : q ∈ T) : ¬q ∣ m := by
    intro hd
    exact (ht q hq).2.2 (by rw [hm,sq]; exact mul_dvd_mul hd (Finset.dvd_prod_of_mem id hq))
  have hs : T ⊆ S := fun q hq => (ht q hq).2.1
  have hp : 0 < m := Nat.pos_of_dvd_of_pos (by rw [hm]; exact dvd_mul_right _ _) hn
  have hd' : m ∣ n := hm.symm ▸ dvd_mul_right m (modulus T)
  refine ⟨m,modulus T,hm,absorbs hp ((Nat.le_of_dvd hn hd').trans hu) ?_,
    Finset.prod_dvd_prod_of_subset _ _ _ hs,Nat.coprime_prod_right_iff.mpr ?_⟩
  · intro q hq hqm
    by_contra hb
    exact hc q (Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hq,hqm.trans hd',hn.ne'⟩,hb⟩) hqm
  · exact fun q hq => ((ht q hq).1.coprime_iff_not_dvd.mpr (hc q hq)).symm

structure Covers (s : Supports X) (p : ℕ) (S : Finset ℕ) : Prop where
  sign : Residues p
  high : p+1 ≤ X
  pred : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p-1 → q ∈ s.A
  succ : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ s.B ∨ q ∈ S ∧ ¬q^2 ∣ p+1

theorem old (h : Covers s p S) (ht : t ≡ 1 [MOD 4*left s]) (hb : 2*right s ∣ t+1) :
    OldConditions p t (d s) (modulus S) := by
  have h8 := h.sign.1
  have hu := h.high
  let a := (p-1)/4
  let b := (p+1)/2
  have ha : p-1 = 4*a := by unfold a; omega
  have he : p+1 = 2*b := by unfold b; omega
  have hd : a ∣ p-1 := ha.symm ▸ dvd_mul_left a 4
  have hd' : b ∣ p+1 := he.symm ▸ dvd_mul_left b 2
  have hpa : a ∣ left s := by
    refine absorbs (by omega) (by omega) fun q hq hqa =>
      h.pred q hq ?_ (hqa.trans hd)
    intro hh; subst q
    omega
  have hpb : ∀ q : ℕ, q.Prime → q ∣ b → q ∈ s.B ∨ q ∈ S ∧ ¬q^2 ∣ b := by
    intro q hq hqb
    rcases h.succ q hq (by intro hh; subst q; omega) (hqb.trans hd') with hh|⟨hs,hn⟩
    · exact .inl hh
    · exact .inr ⟨hs,fun h => hn (h.trans hd')⟩
  obtain ⟨m,r,hm,hl,hr,hc⟩ := split (by omega : 0 < b) (by omega : b ≤ X) hpb
  have h2 : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
    have hh : 2 ∣ b := h.trans (hm.symm ▸ dvd_mul_left r m)
    omega
  have h1 : p-1 ∣ 4*left s := by rw [ha]; exact mul_dvd_mul dvd_rfl hpa
  have h4 : 4*left s ∣ d s :=
    (mul_dvd_mul (by decide : 4 ∣ 8) (dvd_refl _)).trans (dvd_mul_right _ _)
  have h3 : 2*m ∣ 2*right s := mul_dvd_mul dvd_rfl hl
  have h6 : 2*right s ∣ d s := mul_dvd_mul
    ((by decide : 2 ∣ 8).trans (dvd_mul_right _ _)) dvd_rfl
  exact ⟨h1.trans h4,ht.of_dvd h1,2*m,r,by rw [he,hm,mul_assoc],
    h3.trans h6,hr,h2.mul_left hc,h3.trans hb⟩

end BPSW.PaidPoint

#check @BPSW.PaidPoint.split
#check @BPSW.PaidPoint.old
#print axioms BPSW.PaidPoint.split
#print axioms BPSW.PaidPoint.old
