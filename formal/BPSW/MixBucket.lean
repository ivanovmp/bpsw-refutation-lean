import BPSW.MixSpectrum
import BPSW.MasterDraw

set_option Elab.async false
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MasterRecord BPSW.MixPair BPSW.MixTest BPSW.MixSpectrum

namespace BPSW.MixBucket

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d}
    {W : ℕ → Finset ℕ} {Y B J j : ℕ}

def cap (Y B J j : ℕ) : ℕ := if j < J then j ^ B else Y ^ 2

theorem count {b : ℕ} (hw : Primes (W b)) (hn : (W b).card ≤ B)
    (hy : modulus (W b) ≤ Y ^ 2) (hj : 0 < j) :
    (bucket (fun t => modulus (W t)) J j b).card ≤ cap Y B J j := by
  let S := W b
  let V := bucket (fun t => modulus (W t)) J j b
  unfold cap
  split
  · next h =>
      have he (χ : ↥V) : χ.val ^ j = 1 := by
        have hmin : min (orderOf χ.val) J = j := (Finset.mem_filter.mp χ.property).2
        have ho : orderOf χ.val = j := by omega
        exact orderOf_dvd_iff_pow_eq_one.mp ho.dvd
      let g (χ : ↥V) : {ν : Ch (modulus S) // ν ^ j = 1} := ⟨χ.val,he χ⟩
      have hin : Function.Injective g := fun _ _ ht => Subtype.ext (congrArg (fun x : {ν : Ch (modulus S) // ν ^ j = 1} => x.val) ht)
      have hh := (Nat.card_le_card_of_injective g hin).trans (MixCount.card_power_kernel hw j)
      rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hh
      refine hh.trans ?_
      calc
        _ ≤ ∏ _p ∈ W b, j := Finset.prod_le_prod' fun p _ => Nat.gcd_le_right (p-1) hj
        _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hj hn
  · letI : NeZero (modulus (W b)) := ⟨Finset.prod_ne_zero_iff.mpr fun p hp => (hw p hp).ne_zero⟩
    exact (Finset.card_le_univ V).trans ((MasterDraw.char_bound _).trans hy)

theorem cover {T : Finset ℕ} (hw : ∀ b ∈ T, Primes (W b))
    (hy : ∀ b ∈ T, modulus (W b) ≤ Y ^ 2)
    {F : ℝ} (hf : ∀ b ∈ T, ∀ p ∈ W b, F ≤ p)
    {κ : Type*} (v : κ → Window P.X)
    (hc : ∀ n : ℝ, F ≤ n → n ≤ (Y : ℝ) ^ 4 →
      ∃ k, (v k).F ≤ n ∧ n ≤ 2 * (v k).F)
    (b : ℕ) (hb : b ∈ T) (b' : ℕ) (hb' : b' ∈ T) (S : Finset ℕ)
    (hs : S ⊆ W b ∪ W b') (hne : S.Nonempty) :
    ∃ k, (v k).F ≤ (modulus S : ℝ) ∧ (modulus S : ℝ) ≤ 2 * (v k).F := by
  have hp : Primes (W b ∪ W b') := fun p h =>
    (Finset.mem_union.mp h).elim (hw b hb p) (hw b' hb' p)
  apply hc
  · obtain ⟨p,hp'⟩ := hne
    have hh := (Finset.mem_union.mp (hs hp')).elim (hf b hb p) (hf b' hb' p)
    exact hh.trans (Nat.cast_le.mpr (Nat.le_of_dvd
      (Finset.prod_pos fun q hq => (hp q (hs hq)).pos) (Finset.dvd_prod_of_mem id hp')))
  · have h1 : modulus S ≤ modulus (W b ∪ W b') :=
      Nat.le_of_dvd (Finset.prod_pos fun q hq => (hp q hq).pos)
        (Finset.prod_dvd_prod_of_subset _ _ id hs)
    have h2 : modulus (W b ∪ W b') ∣ modulus (W b) * modulus (W b') :=
      Dvd.intro (modulus (W b ∩ W b')) (by unfold modulus; exact Finset.prod_union_inter)
    have h3 := Nat.le_of_dvd (mul_pos
      (show 0 < modulus (W b) from Finset.prod_pos fun p h => (hw b hb p h).pos)
      (show 0 < modulus (W b') from Finset.prod_pos fun p h => (hw b' hb' p h).pos)) h2
    have h4 := (h1.trans h3).trans (Nat.mul_le_mul (hy b hb) (hy b' hb'))
    rw [← pow_add] at h4
    exact_mod_cast h4

end BPSW.MixBucket

#check @BPSW.MixBucket.count
#check @BPSW.MixBucket.cover
#print axioms BPSW.MixBucket.count
#print axioms BPSW.MixBucket.cover
