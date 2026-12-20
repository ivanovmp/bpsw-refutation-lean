import BPSW.NegFifteenProduct

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.NegFifteenSingle

open NegFifteenProduct NegFifteenFullNeighbours

/-- An old product of odd order is trivial on the paid part of the
squared neighbour modulus of the final prime. -/
theorem paid_one {a P t d M e : ℕ} (ht : a * P ≡ t [MOD d])
    (ht2 : t ^ 2 ≡ 1 [MOD d]) (he : Odd e) (hP : P ^ e ≡ 1 [MOD d])
    (hM : M ∣ d) (ha : a ^ 2 ≡ 1 [MOD M]) : P ≡ 1 [MOD M] := by
  have hh : (a * P) ^ 2 ≡ 1 [MOD M] := ((ht.pow 2).trans ht2).of_dvd hM
  rw [mul_pow] at hh
  have h2 : P ^ 2 ≡ 1 [MOD M] := by
    simpa only [one_mul] using (ha.mul_right (P ^ 2)).symm.trans hh
  obtain ⟨i, rfl⟩ := he
  rw [pow_succ, pow_mul] at hP
  simpa only [one_pow, one_mul] using
    ((h2.pow i).mul_right P).symm.trans (hP.of_dvd hM)

/-- Labels that divide both successors impose the identity on the
other product. No restriction on the multiplicity in J is needed. -/
theorem shared_one {a P J Q : ℕ} (hQ : Q ∣ a * P + 1)
    (hJ : J ∣ Q) (ha : J ∣ a + 1) : P ≡ 1 [MOD J] := by
  have h₁ : a * P + P ≡ 0 [MOD J] := by
    simpa only [add_mul, one_mul, zero_mul] using
      (Nat.modEq_zero_iff_dvd.mpr ha).mul_right P
  have h₂ : a * P + 1 ≡ 0 [MOD J] := Nat.modEq_zero_iff_dvd.mpr (hJ.trans hQ)
  exact Nat.ModEq.add_left_cancel' _ (h₁.trans h₂.symm)

theorem rest_one {a P t d Q M J R e : ℕ} (ha : 1 ≤ a)
    (ht : a * P ≡ t [MOD d]) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (he : Odd e) (hP : P ^ e ≡ 1 [MOD d]) (hQ : Q ∣ a * P + 1)
    (hs : a ^ 2 - 1 = M * J * R) (hc : M.Coprime J) (hc' : (M * J).Coprime R)
    (hM : M ∣ d) (hJ : J ∣ Q) (hj : J ∣ a + 1) (hr : P ≡ 1 [MOD R]) :
    P ≡ 1 [MOD a ^ 2 - 1] := by
  have ha2 : a ^ 2 ≡ 1 [MOD M] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 a ha)).mpr
    rw [hs]
    exact (dvd_mul_right M J).trans (dvd_mul_right _ _)
  have hpaid := paid_one ht ht2 he hP hM ha2
  have hshared := shared_one hQ hJ hj
  have hb := Nat.mod_lcm hpaid hshared
  rw [hc.lcm_eq_mul] at hb
  simpa only [hc'.lcm_eq_mul, ← hs] using Nat.mod_lcm hb hr

/-- The extra prime may take the successor sign at old labels. -/
theorem witness {A : Finset ℕ} {a t d Q M J R e : ℕ} (hA : A.Nonempty)
    (hout : a ∉ A) (ha : a.Prime ∧ 13 < a ∧ Residues a)
    (hp : ∀ p ∈ A, p.Prime ∧ 13 < p ∧ Residues p)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (htarget : Residues t)
    (ht : a * (∏ p ∈ A, p) ≡ t [MOD d]) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (he : Odd e) (hP : (∏ p ∈ A, p) ^ e ≡ 1 [MOD d])
    (hQ : Q ∣ a * (∏ p ∈ A, p) + 1)
    (hOld : ∀ p ∈ A, OldConditions p t d Q)
    (hs : a ^ 2 - 1 = M * J * R) (hc : M.Coprime J) (hc' : (M * J).Coprime R)
    (hM : M ∣ d) (hJ : J ∣ Q) (hj : J ∣ a + 1) (hr : (∏ p ∈ A, p) ≡ 1 [MOD R]) :
    ProductWitness A {a} t d Q := by
  have hset : A ∪ {a} = insert a A := by ext; simp
  have hprod : candidate A {a} = a * (∏ p ∈ A, p) := by
    rw [candidate, hset, Finset.prod_insert hout]
  refine ⟨by simpa using hout, ?_, ?_, hd, htarget, hprod.symm ▸ ht, ?_, hOld, ?_⟩
  · rw [hset, Finset.card_insert_of_notMem hout]
    exact Nat.succ_le_succ (Finset.card_pos.mpr hA)
  · intro p h
    rcases Finset.mem_union.mp h with h | h
    · exact hp p h
    · exact (Finset.mem_singleton.mp h).symm ▸ ha
  · rwa [hprod]
  · intro p h
    obtain rfl := Finset.mem_singleton.mp h
    refine ⟨1, p ^ 2 - 1, (one_mul _).symm, Nat.coprime_one_left _, one_dvd _,
      by rw [Nat.ModEq, Nat.mod_one, Nat.mod_one], ?_⟩
    rw [hset, Finset.erase_insert hout]
    exact rest_one ha.1.one_le ht ht2 he hP hQ hs hc hc' hM hJ hj hr

end BPSW.NegFifteenSingle
#check @BPSW.NegFifteenSingle.paid_one
#print axioms BPSW.NegFifteenSingle.paid_one
#check @BPSW.NegFifteenSingle.shared_one
#print axioms BPSW.NegFifteenSingle.shared_one
#check @BPSW.NegFifteenSingle.rest_one
#print axioms BPSW.NegFifteenSingle.rest_one
#check @BPSW.NegFifteenSingle.witness
#print axioms BPSW.NegFifteenSingle.witness
