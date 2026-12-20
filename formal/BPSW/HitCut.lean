import BPSW.HitRisk
import BPSW.HitDeletion

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.TestSpectrum BPSW.WordRange BPSW.WordLabels BPSW.MasterCrt
open BPSW.HitMoment BPSW.HitSpread BPSW.HitDeletion

namespace BPSW.HitCut

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

theorem representatives (T : Finset ℕ) (ht : T ⊆ l.S) :
    ∃ y : ℕ → (ZMod (modulus T))ˣ, ∀ i, (y (P.b i) : ZMod (modulus T)) = P.b i := by
  have hc (i) : ∃ v : (ZMod (modulus T))ˣ, (v : ZMod (modulus T)) = P.b i :=
    PrimitivePower.unit_of_coordinates (P.b i) (fun p => P.u p i)
      (fun p hp => P.unit p (ht hp) i)
  choose v hv using hc
  let y (n : ℕ) := if hn : ∃ i, P.b i = n then v hn.choose else 1
  refine ⟨y,fun i => ?_⟩
  have he : ∃ j, P.b j = P.b i := ⟨i,rfl⟩
  change ((if hn : ∃ j, P.b j = P.b i then v hn.choose else 1) : (ZMod (modulus T))ˣ).val = _
  rw [dif_pos he,hv,he.choose_spec]

theorem size (I : Finset ι) (a : Finset β) (X : Finset ℕ) {μ e : ℝ} {k : ℕ}
    (hg : HitRisk.good I P.labels P.D μ e a) (hx : (X ∩ high l a).card ≤ k) :
    μ - 2*e - k * (P.D : ℝ) ≤ (survivors P I a X).card ∧
      ((survivors P I a X).card : ℝ) ≤ μ + e := by
  have hs := (loss P I a X).trans (Nat.add_le_add_left (Nat.mul_le_mul_right P.D hx) _)
  have he : ((trim P.labels (points I P.labels a) P.D).card : ℝ) ≤
      (survivors P I a X).card + k * (P.D : ℝ) := by exact_mod_cast hs
  have hu : survivors P I a X ⊆ points I P.labels a :=
    (HitDeletion.sub P I a X).trans (Finset.filter_subset _ _)
  exact ⟨sub_le_iff_le_add.mpr (hg.1.trans he),
    (Nat.cast_le.mpr (Finset.card_le_card hu)).trans hg.2⟩

/-- The order bound and the angular bound now use a single numerical
condition before the deletion. The selected coordinates are exactly the
high labels left after that deletion. -/
theorem exists_cut (I F : Finset ι) (a : Finset β) (X : Finset ℕ) {μ e ζ : ℝ} {k : ℕ}
    (hm : ∀ i ∈ I, (∏ r ∈ P.labels i, P.p r) = P.ρ)
    (hg : HitRisk.good I P.labels P.D μ e a) (hx : (X ∩ high l a).card ≤ k)
    (hz : 0 ≤ ζ)
    (hs : P.R + (↑(P.s+1 : ℕ) : ℝ) * (1 + P.width * (P.D : ℝ)) + (P.m : ℝ) * P.D +
      1600 * (P.qmax : ℝ) ^ 2 * ((μ + e + F.card) * ζ) ≤ μ - 2*e - k * (P.D : ℝ)) :
    ∃ c : Cut P a, c.T = high l a \ X ∧ c.B = survivors P I a X ∧
      c.C = c.B ∪ F ∧ c.δ = c.C.card * ζ := by
  let T := high l a \ X
  let C := survivors P I a X ∪ F
  have ht : T ⊆ high l a := Finset.sdiff_subset
  have hu := ht.trans (high_subset l a)
  obtain ⟨y,hy⟩ := representatives P T hu
  obtain ⟨hlo,hhi⟩ := size P I a X hg hx
  have hC : (C.card : ℝ) ≤ μ + e + F.card := by
    refine le_trans ?_ (add_le_add hhi le_rfl)
    exact_mod_cast Finset.card_union_le (survivors P I a X) F
  refine ⟨{
    T := T
    subT := ht
    hT := fun p hp => l.prime p (hu hp)
    y := y
    B := survivors P I a X
    C := C
    sub := Finset.subset_union_left
    hy := fun i _ => hy i
    induced := induced P I a X
    marginal := fun i hi => hm i (original P I a X i hi)
    degree := HitDeletion.degree P I a X
    δ := C.card * ζ
    positive := mul_nonneg (Nat.cast_nonneg _) hz
    room := ?_ },rfl,rfl,rfl,rfl⟩
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hC hz) (by positivity))) (hs.trans hlo)

end BPSW.HitCut

#check @BPSW.HitCut.representatives
#check @BPSW.HitCut.size
#check @BPSW.HitCut.exists_cut
#print axioms BPSW.HitCut.representatives
#print axioms BPSW.HitCut.size
#print axioms BPSW.HitCut.exists_cut
