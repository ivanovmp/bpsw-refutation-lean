import BPSW.MixPrimitive
import BPSW.MixTest

set_option Elab.async false
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MasterRecord BPSW.MixPair BPSW.MixTest

namespace BPSW.MixSpectrum

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)
    {T : Finset ℕ} (W : ℕ → Finset ℕ)

def large (J n : ℕ) : Prop :=
  ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
    (Fintype.card ι : ℝ) / (J : ℝ)^2 ≤ ‖∑ i, χ (P.b i : ZMod n)‖

/-- Only conductors occurring in an actual union of two rough parts
are charged to the exceptional set. -/
noncomputable def exceptional (T : Finset ℕ) (J : ℕ) (v : Window P.X) :=
  (((T ×ˢ T).biUnion fun ab : ℕ × ℕ => (W ab.1 ∪ W ab.2).powerset).image modulus).filter
    fun n : ℕ => v.F ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * v.F ∧ large P J n

theorem card [Nonempty ι] {J : ℕ} (hJ : 0 < J) (hmax : 1000 * log J ≤ log P.X)
    (T : Finset ℕ) (v : Window P.X) :
    ((exceptional P W T J v).card : ℝ) ≤ v.F ^ (21 / 100 : ℝ) := by
  refine ConductorScale.card_le P.b P.inj P.prime P.hx _ ?_ (fun _ => 1)
    (fun _ => norm_one) v.pos (Nat.cast_pos.mpr hJ) v.one v.lower P.pop v.max
    hmax v.lo v.hi ?_
  · intro n hn
    obtain ⟨_,h1,h2,_⟩ := Finset.mem_filter.mp hn
    exact ⟨Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (v.one.trans h1)),h2⟩
  · intro n hn
    obtain ⟨χ,hχ,hbig⟩ := (Finset.mem_filter.mp hn).2.2.2
    exact ⟨χ,hχ,by simpa only [one_mul] using hbig⟩

noncomputable def contain (T : Finset ℕ) (n : ℕ) :=
  (T ×ˢ T).filter fun ab : ℕ × ℕ => n.primeFactors ⊆ W ab.1 ∪ W ab.2

noncomputable def common (T : Finset ℕ) :=
  (T ×ˢ T).filter fun ab : ℕ × ℕ => ¬ Disjoint (W ab.1) (W ab.2)

variable {κ : Type*} [Fintype κ]

noncomputable def bad (T : Finset ℕ) (J : ℕ) (v : κ → Window P.X) :=
  common W T ∪ Finset.univ.biUnion (fun k =>
    (exceptional P W T J (v k)).biUnion (contain W T))

/-- All powers below j of every ratio outside the same fixed set
have small means, for every layer j at once. -/
theorem regular_of_windows (r : ∀ a, ℕ → (ZMod (modulus (W a)))ˣ)
    (hw : ∀ b ∈ T, Primes (W b))
    (hr : ∀ b ∈ T, ∀ i, (r b (P.b i) : ZMod (modulus (W b))) = P.b i)
    {J : ℕ} (v : κ → Window P.X)
    (cover : ∀ b ∈ T, ∀ b' ∈ T, ∀ S ⊆ W b ∪ W b', S.Nonempty →
      ∃ k, (v k).F ≤ (modulus S : ℝ) ∧ (modulus S : ℝ) ≤ 2 * (v k).F)
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ J) :
    regular r P T J j (bad P W T J v) := by
  intro b hb b' hb' hbad χ hχ μ _ k hk hkj
  have hp : (b,b') ∈ T ×ˢ T := Finset.mem_product.mpr ⟨hb,hb'⟩
  have hd : Disjoint (W b) (W b') := by
    by_contra hn
    exact hbad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,hn⟩))
  have ho : k < orderOf χ :=
    hkj.trans_le ((Finset.mem_filter.mp hχ).2.symm.trans_le (min_le_left (orderOf χ) J))
  obtain ⟨S,hS,hne,η,hη,he⟩ :=
    MixPrimitive.exists_character_ratio_pow (hw b hb) (hw b' hb') hd χ μ hk ho
  obtain ⟨i,hlo,hhi⟩ := cover b hb b' hb' S hS hne
  by_contra! hlarge
  have hl : large P J (modulus S) := by
    refine ⟨η,hη,?_⟩
    have hv (t) : η (P.b t : ZMod (modulus S)) = ratio r χ μ (P.b t)^k :=
      he _ _ _ (hr b hb t) (hr b' hb' t)
    simp_rw [hv]
    refine le_trans ?_ hlarge.le
    gcongr
  have hex : modulus S ∈ exceptional P W T J (v i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S,Finset.mem_biUnion.mpr
      ⟨(b,b'),hp,Finset.mem_powerset.mpr hS⟩,rfl⟩,hlo,hhi,hl⟩
  have heq : (modulus S).primeFactors = S := Nat.primeFactors_prod fun p h =>
    (Finset.mem_union.mp (hS h)).elim (hw b hb p) (hw b' hb' p)
  apply hbad
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨_,hex,Finset.mem_filter.mpr ⟨hp,?_⟩⟩⟩)
  rwa [heq]

end BPSW.MixSpectrum

#check @BPSW.MixSpectrum.card
#check @BPSW.MixSpectrum.regular_of_windows
#print axioms BPSW.MixSpectrum.card
#print axioms BPSW.MixSpectrum.regular_of_windows
