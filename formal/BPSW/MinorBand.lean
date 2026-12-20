import BPSW.BandBudget
import BPSW.BandMass
import BPSW.PairTags

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open Filter BPSW.BandGrid BPSW.BandFamily

namespace BPSW.MinorBand

def R (J b : ℕ) (I : Finset ℕ) := ∑ i ∈ I, hi J b i

theorem bounds {J b : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hb : 0 < b) (hg : 1 ≤ g J b) (h : Family J b I P) : (R J b I)^8 ≤ J^8*b := by
  by_cases hI : I.Nonempty
  · let S := I.image (hi J b)
    have hS : S.Nonempty := hI.image _
    let Q := S.max' hS
    have hQmem : Q ∈ I.image (hi J b) := Finset.max'_mem S hS
    obtain ⟨i, hiI, hiQ⟩ := Finset.mem_image.mp hQmem
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp (h.small hiI))
    have hQ : Q^8 ≤ b := by
      change hi J b i = Q at hiQ
      rw [← hiQ]
      exact (limits hb hg hij).2.1
    have hR : R J b I ≤ J*Q := calc
      _ ≤ ∑ _i ∈ I, Q := Finset.sum_le_sum fun r hr =>
        Finset.le_max' S _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
      _ = _ := by simp [h.card]
    calc
      _ ≤ (J*Q)^8 := Nat.pow_le_pow_left hR _
      _ = J^8*Q^8 := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hQ
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simp [R, he]

theorem product (J : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    (∏ i ∈ I, MarkHarmonic.mass (P i)) ≤ (b : ℝ) := by
  filter_upwards [BandBudget.eventual J] with b hb
  intro I P h
  exact (BandMass.bounds h hb.1 hb.2).2.1.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2)

private theorem band_member {J b i p : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (h : Family J b I P) (hiI : i ∈ I) (hp : p ∈ P i) :
    p.Prime ∧ (2 : ℕ)^(lo J b i) < p ∧ p ≤ (2 : ℕ)^(hi J b i) := by
  obtain ⟨hx, hprime⟩ := Finset.mem_filter.mp (h.band i hiI hp)
  exact ⟨hprime, Finset.mem_Ioc.mp hx⟩

theorem prime_lower (J C : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ i ∈ I, ∀ p ∈ P i, p.Prime ∧ b^C < p := by
  filter_upwards [BandGrid.grows J (10*C+4)] with b hb
  intro I P h i hiI p hp
  have hmem := band_member h hiI hp
  exact ⟨hmem.1, (BandSize.lower (K := J) (b := b) (C := C) hb i).2.trans_lt hmem.2.1⟩

theorem tags_lower (J C : ℕ) (hJ : 1 ≤ J) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ y : ℕ, (PairTags.tags I P y).Nonempty → b^C ≤ 2^y := by
  filter_upwards [BandGrid.grows J (10*C+4)] with b hb
  intro I P h y hy
  obtain ⟨a, ha⟩ := hy
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  have hlog := (Finset.mem_filter.mp hf).2
  have hI : I.Nonempty := Finset.card_pos.mp (by rw [h.card]; exact hJ)
  obtain ⟨i, hiI⟩ := hI
  let ix : ↥I := ⟨i, hiI⟩
  have hpos := TagChoice.positive (fun i hiI p hp => (band_member h hiI hp).1) f
  have hle : (f ix).val ≤ TagChoice.product f :=
    Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (fun j => (f j).val) (Finset.mem_univ ix))
  have hlo : (2 : ℕ)^(lo J b i) ≤ TagChoice.product f :=
    (band_member h hiI (f ix).property).2.1.le.trans hle
  have hyLo := Nat.le_log_of_pow_le (by decide : 1 < 2) hlo
  rw [hlog] at hyLo
  exact (BandSize.lower (K := J) (b := b) (C := C) hb i).2.trans (Nat.pow_le_pow_right (by decide) hyLo)

end BPSW.MinorBand

#check @BPSW.MinorBand.bounds
#check @BPSW.MinorBand.product
#check @BPSW.MinorBand.prime_lower
#check @BPSW.MinorBand.tags_lower
#print axioms BPSW.MinorBand.bounds
#print axioms BPSW.MinorBand.product
#print axioms BPSW.MinorBand.prime_lower
#print axioms BPSW.MinorBand.tags_lower
