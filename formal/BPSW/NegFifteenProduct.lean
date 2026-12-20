import BPSW.NegFifteenFullNeighbours

namespace BPSW.NegFifteenProduct

open scoped BigOperators
open BPSW.NegFifteenFullNeighbours

/-- The selected old and auxiliary primes give the candidate input. -/
def candidate (A B : Finset ℕ) : ℕ := ∏ p ∈ A ∪ B, p

/-- For an old prime, the progression supplies the predecessor and the paid
part of the successor. The remaining successor part is supplied by Q. -/
structure OldConditions (p t d Q : ℕ) : Prop where
  pred_dvd : p - 1 ∣ d
  pred_mod : t ≡ 1 [MOD p - 1]
  succ_split : ∃ M R : ℕ, p + 1 = M * R ∧ M ∣ d ∧ R ∣ Q ∧
    M.Coprime R ∧ M ∣ t + 1

/-- For an auxiliary prime, the progression and the product excluding p
supply the two coprime parts of its squared neighbour modulus. -/
def AuxiliaryConditions (S : Finset ℕ) (p t d : ℕ) : Prop :=
  ∃ M R : ℕ, p ^ 2 - 1 = M * R ∧ M.Coprime R ∧ M ∣ d ∧
    t ≡ p [MOD M] ∧ (∏ r ∈ S.erase p, r) ≡ 1 [MOD R]

/-- The finite arithmetic data required of a hit in the minus-fifteen
construction. -/
structure ProductWitness (A B : Finset ℕ) (t d Q : ℕ) : Prop where
  disjoint : Disjoint A B
  two_le_card : 2 ≤ (A ∪ B).card
  primes : ∀ p ∈ A ∪ B, p.Prime ∧ 13 < p ∧ Residues p
  modulus_dvd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  target_residues : Residues t
  target_mod : candidate A B ≡ t [MOD d]
  residual_dvd : Q ∣ candidate A B + 1
  old : ∀ p ∈ A, OldConditions p t d Q
  auxiliary : ∀ p ∈ B, AuxiliaryConditions (A ∪ B) p t d

private theorem residues_of_target {N t d : ℕ}
    (hMod : N ≡ t [MOD d]) (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d)
    (ht : Residues t) : Residues N := by
  have hResidue (r : ℕ) (hr : r ∣ 8 * 3 * 5 * 7 * 11 * 13) :
      N % r = t % r := hMod.of_dvd (hr.trans hd)
  exact ⟨(hResidue 8 (by decide)).trans ht.1,
    (hResidue 3 (by decide)).trans ht.2.1,
    (hResidue 5 (by decide)).trans ht.2.2.1,
    (hResidue 7 (by decide)).trans ht.2.2.2.1,
    (hResidue 11 (by decide)).trans ht.2.2.2.2.1,
    (hResidue 13 (by decide)).trans ht.2.2.2.2.2⟩

theorem old_neighbours {N p t d Q : ℕ}
    (hN : 1 ≤ N) (hMod : N ≡ t [MOD d]) (hQ : Q ∣ N + 1)
    (hOld : OldConditions p t d Q) : p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1 := by
  have hPred := (hMod.of_dvd hOld.pred_dvd).trans hOld.pred_mod
  obtain ⟨M, R, hSplit, hMd, hRQ, hCop, hMt⟩ := hOld.succ_split
  have hAdd := (hMod.of_dvd hMd).add_right 1
  have hMN : M ∣ N + 1 :=
    Nat.modEq_zero_iff_dvd.mp (hAdd.trans (Nat.modEq_zero_iff_dvd.mpr hMt))
  refine ⟨(Nat.modEq_iff_dvd' hN).mp hPred.symm, ?_⟩
  rw [hSplit]
  exact hCop.mul_dvd_of_dvd_of_dvd hMN (hRQ.trans hQ)

theorem auxiliary_product_modEq_square_sub_one {S : Finset ℕ} {p t d : ℕ}
    (hp : p ∈ S) (hMod : (∏ r ∈ S, r) ≡ t [MOD d])
    (hAux : AuxiliaryConditions S p t d) :
    (∏ r ∈ S, r) ≡ p [MOD p ^ 2 - 1] := by
  obtain ⟨M, R, hSplit, hCop, hMd, ht, hRest⟩ := hAux
  have hModM := (hMod.of_dvd hMd).trans ht
  have hProduct : (∏ r ∈ S.erase p, r) * p = ∏ r ∈ S, r :=
    Finset.prod_erase_mul S (fun r => r) hp
  have hModR : (∏ r ∈ S, r) ≡ p [MOD R] := by
    simpa only [hProduct, one_mul] using hRest.mul_right p
  simpa only [hCop.lcm_eq_mul, ← hSplit] using Nat.mod_lcm hModM hModR

private theorem neighbours_of_square_modEq {N p : ℕ}
    (hN : 1 ≤ N) (hp : 1 ≤ p) (hMod : N ≡ p [MOD p ^ 2 - 1]) :
    p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1 := by
  have hFactor : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left]
    ring
  have hPred : p - 1 ∣ p ^ 2 - 1 := hFactor ▸ dvd_mul_right (p - 1) (p + 1)
  have hSucc : p + 1 ∣ p ^ 2 - 1 := hFactor ▸ dvd_mul_left (p + 1) (p - 1)
  have hpPred : 1 ≡ p [MOD p - 1] := (Nat.modEq_iff_dvd' hp).mpr dvd_rfl
  have hpSucc : p + 1 ≡ 0 [MOD p + 1] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  exact ⟨(Nat.modEq_iff_dvd' hN).mp (hpPred.trans (hMod.of_dvd hPred).symm),
    Nat.modEq_zero_iff_dvd.mp (((hMod.of_dvd hSucc).add_right 1).trans hpSucc)⟩

private theorem prime_dvd_product_iff {S : Finset ℕ}
    (hPrime : ∀ r ∈ S, Nat.Prime r) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ r ∈ S, r) ↔ p ∈ S := by
  constructor
  · intro hd
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp hd
    exact (Nat.prime_dvd_prime_iff_eq hp (hPrime r hr)).mp hpr ▸ hr
  · exact fun h => Finset.dvd_prod_of_mem (fun r : ℕ => r) h

private theorem squarefree_product {S : Finset ℕ} (hPrime : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpPrime := hPrime p (Finset.mem_insert_self p S)
    have hSPrime (q : ℕ) (hq : q ∈ S) := hPrime q (Finset.mem_insert_of_mem hq)
    have hCoprime : p.Coprime (∏ q ∈ S, q) :=
      hpPrime.coprime_iff_not_dvd.mpr (fun hd =>
        hp ((prime_dvd_product_iff hSPrime hpPrime).mp hd))
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul hCoprime).mpr ⟨hpPrime.squarefree, ih hSPrime⟩

/-- A product with the prescribed arithmetic data gives the finite
full-neighbour witness for the original minus-fifteen SS test. -/
theorem fullNeighbourWitness_of_product {A B : Finset ℕ} {t d Q : ℕ}
    (h : ProductWitness A B t d Q) : FullNeighbourWitness (candidate A B) := by
  have hPrime (p : ℕ) (hp : p ∈ A ∪ B) := (h.primes p hp).1
  have hPrimeDvd {p : ℕ} (hp : p.Prime) :
      p ∣ candidate A B ↔ p ∈ A ∪ B := prime_dvd_product_iff hPrime hp
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp
    (lt_of_lt_of_le (by decide : 1 < 2) h.two_le_card)
  have hNpos : 1 ≤ candidate A B := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr (fun r hr => (hPrime r hr).ne_zero))
  have hNeighbours (r : ℕ) (hr : r ∈ A ∪ B) :
      r - 1 ∣ candidate A B - 1 ∧ r + 1 ∣ candidate A B + 1 := by
    rcases Finset.mem_union.mp hr with hrA | hrB
    · exact old_neighbours hNpos h.target_mod h.residual_dvd (h.old r hrA)
    · exact neighbours_of_square_modEq hNpos (hPrime r hr).one_le
        (auxiliary_product_modEq_square_sub_one hr h.target_mod (h.auxiliary r hrB))
  refine ⟨?_, squarefree_product hPrime,
    residues_of_target h.target_mod h.modulus_dvd h.target_residues,
    fun r hr hd => (h.primes r ((hPrimeDvd hr).mp hd)).2.2,
    fun r hr hd => (hNeighbours r ((hPrimeDvd hr).mp hd)).1,
    fun r hr hd => (hNeighbours r ((hPrimeDvd hr).mp hd)).2⟩
  intro hNPrime
  have hEqp := (Nat.prime_dvd_prime_iff_eq (hPrime p hp) hNPrime).mp
    ((hPrimeDvd (hPrime p hp)).mpr hp)
  have hEqq := (Nat.prime_dvd_prime_iff_eq (hPrime q hq) hNPrime).mp
    ((hPrimeDvd (hPrime q hq)).mpr hq)
  exact hpq (hEqp.trans hEqq.symm)

/-- Existence of the finite product data contradicts universal correctness
of the original SS Boolean. -/
theorem not_correct_ss_of_exists_product
    (hExists : ∃ A B : Finset ℕ, ∃ t d Q : ℕ, ProductWitness A B t d Q) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  obtain ⟨A, B, t, d, Q, h⟩ := hExists
  exact (not_correct_ss_ww_of_exists_full_neighbours
    ⟨candidate A B, fullNeighbourWitness_of_product h⟩).1

end BPSW.NegFifteenProduct

#check @BPSW.NegFifteenProduct.old_neighbours
#check @BPSW.NegFifteenProduct.auxiliary_product_modEq_square_sub_one
#check @BPSW.NegFifteenProduct.fullNeighbourWitness_of_product
#check @BPSW.NegFifteenProduct.not_correct_ss_of_exists_product
#print axioms BPSW.NegFifteenProduct.old_neighbours
#print axioms BPSW.NegFifteenProduct.auxiliary_product_modEq_square_sub_one
#print axioms BPSW.NegFifteenProduct.fullNeighbourWitness_of_product
#print axioms BPSW.NegFifteenProduct.not_correct_ss_of_exists_product
