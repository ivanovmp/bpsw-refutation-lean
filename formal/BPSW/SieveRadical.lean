import BPSW.SieveLoss

set_option Elab.async false
set_option maxHeartbeats 550000
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.SieveRadical

def required (D n : ℕ) := n.primeFactors.filter fun p => ¬ p ∣ D

variable {Q W S : Finset ℕ} {D n b : ℕ}

theorem prime (D n : ℕ) : Primes (required D n) :=
  fun _ h => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1

theorem large (hd : SievePaid.small ∣ D) {p : ℕ} (h : p ∈ required D n) :
    17 ≤ p := by
  by_contra! hh
  have hc : ∀ i : Fin 17, i.val.Prime → i.val ∣ SievePaid.small := by decide
  exact (Finset.mem_filter.mp h).2 ((hc ⟨p,hh⟩ (prime D n p h)).trans hd)

theorem shrink (hp : Primes W) (hd : ∀ p ∈ W, ¬p ∣ D) (hn : 0 < n)
    (h : n ∣ b * modulus W) : n ∣ b * modulus (required D n) := by
  let R := required D n
  have hc : n.Coprime (modulus (W \ R)) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hm => ?_
    obtain ⟨hw,hr⟩ := Finset.mem_sdiff.mp hm
    exact ((hp p hw).coprime_iff_not_dvd.mpr fun hx =>
      hr (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp p hw,hx,hn.ne'⟩,hd p hw⟩)).symm
  have he : modulus (W ∩ R) * modulus (W \ R) = modulus W := by
    rw [modulus,modulus,← Finset.prod_union (by simp [Finset.disjoint_left]; aesop)]
    congr 1
    ext p
    simp
    tauto
  rw [← he,← mul_assoc] at h
  exact (hc.dvd_of_dvd_mul_right h).trans (mul_dvd_mul (dvd_refl _)
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right))

theorem size (hQ : Primes Q) (hW : Primes W)
    (hd : ∀ p ∈ Q, ¬p ∣ D) (hw : ∀ p ∈ W, ¬p ∣ D)
    (hn : 0 < n) (hD : 0 < D) (h : n ∣ D * modulus Q * modulus W) :
    n ≤ D * modulus (required D n)^2 := by
  have hh := shrink hW hw hn h
  rw [mul_right_comm] at hh
  have hu := shrink hQ hd hn hh
  rw [mul_assoc,← pow_two] at hu
  exact Nat.le_of_dvd (mul_pos hD (pow_pos
    (Finset.prod_pos fun i hi => (prime D n i hi).pos) _)) hu

theorem missing (hQ : Primes Q) (hW : Primes W) (hs : Q ⊆ S)
    (h : n ∣ D * modulus Q * modulus W) : required D n \ S ⊆ W := by
  intro p hp
  obtain ⟨hr,hh⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hf,hd⟩ := Finset.mem_filter.mp hr
  obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hf
  rcases hpr.dvd_mul.mp (hpn.trans h) with hu | hu
  · exact False.elim (hh (hs (PrimitiveCrt.mem_of_dvd hQ hpr ((hpr.dvd_mul.mp hu).resolve_left hd))))
  · exact PrimitiveCrt.mem_of_dvd hW hpr hu

end BPSW.SieveRadical

#check @BPSW.SieveRadical.prime
#check @BPSW.SieveRadical.large
#check @BPSW.SieveRadical.shrink
#check @BPSW.SieveRadical.size
#check @BPSW.SieveRadical.missing
#print axioms BPSW.SieveRadical.prime
#print axioms BPSW.SieveRadical.large
#print axioms BPSW.SieveRadical.shrink
#print axioms BPSW.SieveRadical.size
#print axioms BPSW.SieveRadical.missing
