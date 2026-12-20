import BPSW.MixIncidence

set_option Elab.async false
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.MixSpectrum BPSW.MixIncidence

namespace BPSW.MixCommon

variable {W : ℕ → Finset ℕ} {Y B : ℕ} {T : Finset ℕ}

theorem shared (h : Data T W Y B) {w : ℕ} (hw : ∀ b ∈ T, ∀ p ∈ W b, w ≤ p)
    (hw' : 0 < w) :
    (common W T).card ≤ T.card * (B * (2 * (Y / w + 1))) := by
  let V (p : ℕ) := links W T {p}
  let U (b : ℕ) := (W b).biUnion V
  have hn (b) (hb : b ∈ T) : (U b).card ≤ B * (2 * (Y / w + 1)) := by
    refine le_trans (Finset.card_biUnion_le_card_mul (W b) V _ ?_)
      (Nat.mul_le_mul_right _ (h.count b hb))
    intro p hp
    have hh := MixResidue.card_le (V p) Y (fun a ha => h.bound a (Finset.mem_filter.mp ha).1)
      {p} (by simpa only [Primes, Finset.mem_singleton, forall_eq] using h.prime b hb p hp)
      (fun a ha q hq => h.sign a (Finset.mem_filter.mp ha).1 q ((Finset.mem_filter.mp ha).2 hq))
    simp only [Finset.card_singleton,pow_one,modulus,Finset.prod_singleton] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.div_le_div_left (hw b hb p hp) hw') _))
  let D (b : ℕ) := ({b} : Finset ℕ) ×ˢ U b
  refine le_trans (Finset.card_le_card ?_) (Finset.card_biUnion_le_card_mul T D _ ?_)
  · rintro ⟨b,b'⟩ hh
    obtain ⟨ht,hd⟩ := Finset.mem_filter.mp hh
    obtain ⟨hb,hb'⟩ := Finset.mem_product.mp ht
    obtain ⟨p,hp,hp'⟩ := Finset.not_disjoint_iff.mp hd
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hb',Finset.singleton_subset_iff.mpr hp'⟩⟩⟩⟩
  · intro b hb
    simpa only [D,Finset.card_product,Finset.card_singleton,one_mul] using hn b hb

open BPSW.WordRange BPSW.TestSpectrum

variable {ι β κ : Type*} [Fintype ι] [Nonempty ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

noncomputable def fee (B Y : ℕ) (F : ℝ) :=
  F ^ (21/100 : ℝ) * (4 ^ (B+B) * ((2 * (Y:ℝ))^2 / Real.sqrt F))

theorem window (h : Data T W Y B) {J : ℕ} (hJ : 0 < J)
    (hmax : 1000 * log J ≤ log P.X) (v : Window P.X) :
    (((exceptional P W T J v).biUnion (contain W T)).card : ℝ) ≤ fee B Y v.F := by
  let E := exceptional P W T J v
  let C := (4 : ℝ) ^ (B+B) * ((2 * (Y:ℝ))^2 / Real.sqrt v.F)
  have he (n) (hn : n ∈ E) : ((contain W T n).card : ℝ) ≤ C := by
    obtain ⟨hi,hlo,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨b,b'⟩,hp,hsub⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨hb,hb'⟩ := Finset.mem_product.mp hp
    have hu : S ⊆ W b ∪ W b' := Finset.mem_powerset.mp hsub
    have hprime : Primes S := fun p hh => (Finset.mem_union.mp (hu hh)).elim
      (h.prime b hb p) (h.prime b' hb' p)
    have hcard := (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (h.count b hb) (h.count b' hb')))
    refine (incidence h hprime).trans ?_
    have hv := zero_lt_one.trans_le v.one
    unfold C
    gcongr
    norm_num
  calc
    _ ≤ ∑ n ∈ E, ((contain W T n).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ E, C := Finset.sum_le_sum he
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (MixSpectrum.card P W hJ hmax T v) (by unfold C; positivity)

theorem bound [Fintype κ] (h : Data T W Y B) {w : ℕ} (hw : ∀ b ∈ T, ∀ p ∈ W b, w ≤ p)
    (hw' : 0 < w) {J : ℕ} (hJ : 0 < J) (hmax : 1000 * log J ≤ log P.X)
    (v : κ → Window P.X) :
    ((bad P W T J v).card : ℝ) ≤
      (↑(T.card * (B * (2 * (Y / w + 1))) : ℕ) : ℝ) + ∑ i, fee B Y (v i).F := by
  let V (i) := (exceptional P W T J (v i)).biUnion (contain W T)
  have he : (bad P W T J v).card ≤ (common W T).card + ∑ i, (V i).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hh : ((bad P W T J v).card : ℝ) ≤ ((common W T).card : ℝ) + ∑ i, ((V i).card : ℝ) :=
    by exact_mod_cast he
  exact hh.trans (add_le_add (Nat.cast_le.mpr (shared h hw hw'))
    (Finset.sum_le_sum fun i _ => window P h hJ hmax (v i)))

end BPSW.MixCommon

#check @BPSW.MixCommon.shared
#check @BPSW.MixCommon.window
#check @BPSW.MixCommon.bound
#print axioms BPSW.MixCommon.shared
#print axioms BPSW.MixCommon.window
#print axioms BPSW.MixCommon.bound
