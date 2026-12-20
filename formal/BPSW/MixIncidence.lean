import BPSW.MixSpectrum
import BPSW.MixResidue

set_option Elab.async false
set_option maxHeartbeats 470000
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.MixSpectrum

namespace BPSW.MixIncidence

variable {W : ℕ → Finset ℕ} {Y B : ℕ} {T : Finset ℕ}

structure Data (T : Finset ℕ) (W : ℕ → Finset ℕ) (Y B : ℕ) : Prop where
  prime : ∀ b ∈ T, Primes (W b)
  bound : ∀ b ∈ T, b ≤ Y
  prod : ∀ b ∈ T, modulus (W b) ≤ Y^2
  count : ∀ b ∈ T, (W b).card ≤ B
  sign : ∀ b ∈ T, ∀ p ∈ W b, (b : ZMod p) = 1 ∨ (b : ZMod p) = -1

noncomputable def links (W : ℕ → Finset ℕ) (T S : Finset ℕ) :=
  T.filter fun b => S ⊆ W b

theorem side (h : Data T W Y B) (S : Finset ℕ) :
    ((links W T S).card : ℝ) ≤ 2 ^ S.card * (2 * Y / Real.sqrt (modulus S)) := by
  by_cases hn : (links W T S).Nonempty
  · obtain ⟨b,hb⟩ := hn
    obtain ⟨ht,hs⟩ := Finset.mem_filter.mp hb
    refine MixResidue.card_le_sqrt _ _
      (fun a ha => h.bound a (Finset.mem_filter.mp ha).1) _
      (fun p hp => h.prime b ht p (hs hp))
      (fun a ha p hp => h.sign a (Finset.mem_filter.mp ha).1 p ((Finset.mem_filter.mp ha).2 hp)) ?_
    exact le_trans (Nat.le_of_dvd (Finset.prod_pos fun p hp => (h.prime b ht p hp).pos)
      (Finset.prod_dvd_prod_of_subset _ _ id hs)) (h.prod b ht)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero]
    positivity

theorem piece (h : Data T W Y B) (S U : Finset ℕ) (hu : U ⊆ S) :
    (((links W T U ×ˢ links W T (S \ U)).card : ℕ) : ℝ) ≤
      2 ^ S.card * ((2 * (Y : ℝ))^2 / Real.sqrt (modulus S)) := by
  rw [Finset.card_product,Nat.cast_mul]
  have hk : modulus U * modulus (S \ U) = modulus S := by
    unfold modulus
    rw [mul_comm,Finset.prod_sdiff hu]
  have he : U.card + (S \ U).card = S.card := by
    rw [add_comm,Finset.card_sdiff_add_card_eq_card hu]
  refine (mul_le_mul (side h U) (side h (S \ U)) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_add,he,div_mul_div_comm,← sq,
    ← Real.sqrt_mul (Nat.cast_nonneg _),← Nat.cast_mul,hk]

/-- Each prime of the conductor is assigned to one side of the pair.
A sign is then chosen on that side. The two counts cost at most 4^|S|. -/
theorem incidence (h : Data T W Y B) {S : Finset ℕ} (hs : Primes S) :
    ((contain W T (modulus S)).card : ℝ) ≤
      4 ^ S.card * ((2 * (Y : ℝ))^2 / Real.sqrt (modulus S)) := by
  let V (U : Finset ℕ) := links W T U ×ˢ links W T (S \ U)
  have sub : contain W T (modulus S) ⊆ S.powerset.biUnion V := by
    rintro ⟨b,b'⟩ hh
    obtain ⟨hp,hu⟩ := Finset.mem_filter.mp hh
    rw [show (modulus S).primeFactors = S from Nat.primeFactors_prod hs] at hu
    obtain ⟨hb,hb'⟩ := Finset.mem_product.mp hp
    refine Finset.mem_biUnion.mpr ⟨S ∩ W b,Finset.mem_powerset.mpr Finset.inter_subset_left,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hb,Finset.inter_subset_right⟩,
      Finset.mem_filter.mpr ⟨hb',?_⟩⟩⟩
    intro p h
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
    exact (Finset.mem_union.mp (hu h1)).resolve_left
      (fun hh => h2 (Finset.mem_inter.mpr ⟨h1,hh⟩))
  calc
    _ ≤ ∑ U ∈ S.powerset, ((V U).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _U ∈ S.powerset, (2:ℝ) ^ S.card * ((2 * Y)^2 / Real.sqrt (modulus S)) :=
      Finset.sum_le_sum fun U hU => piece h S U (Finset.mem_powerset.mp hU)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,
        ← mul_assoc,← mul_pow]
      norm_num

end BPSW.MixIncidence

#check @BPSW.MixIncidence.side
#check @BPSW.MixIncidence.piece
#check @BPSW.MixIncidence.incidence
#print axioms BPSW.MixIncidence.side
#print axioms BPSW.MixIncidence.piece
#print axioms BPSW.MixIncidence.incidence
