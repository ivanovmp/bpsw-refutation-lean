import BPSW.HitSpread
import BPSW.WordRange

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.TestSpectrum BPSW.WordRange BPSW.WordLabels BPSW.HitMoment BPSW.HitSpread

namespace BPSW.HitDeletion

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ} {l : Labels M}

noncomputable abbrev B (P : Population ι l d) (I : Finset ι) (a : Finset β) : Finset ι :=
  trim P.labels (points I P.labels a) P.D

/-- From the degree-trimmed set, keep the points whose prime labels avoid X. -/
noncomputable def survivors (P : Population ι l d) (I : Finset ι) (a : Finset β)
    (X : Finset ℕ) : Finset ι :=
  (B P I a).filter fun i => Disjoint X (high l (P.labels i))

theorem sub (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ) :
    survivors P I a X ⊆ B P I a :=
  Finset.filter_subset _ _

private theorem mem_points_of_mem_trim (P : Population ι l d) (I : Finset ι) (a : Finset β)
    {i : ι} (hi : i ∈ B P I a) : i ∈ points I P.labels a :=
  (Finset.mem_filter.mp hi).1

/-- Every lost point meets a removed prime label present in the draw.
The incidence bound charges at most D points to each such label. -/
theorem loss (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ) :
    (B P I a).card ≤ (survivors P I a X).card + (X ∩ high l a).card * P.D := by
  let keep (i : ι) := Disjoint X (high l (P.labels i))
  let hit (r : ℕ) := fibre P.labels (B P I a) (l.tag r)
  have hCover : (B P I a).filter (fun i => ¬keep i) ⊆ (X ∩ high l a).biUnion hit := by
    intro i hi
    obtain ⟨hiB, hNot⟩ := Finset.mem_filter.mp hi
    obtain ⟨r, hrX, hrLabel⟩ := Finset.not_disjoint_iff.mp hNot
    have hiA : P.labels i ⊆ a := (Finset.mem_filter.mp (mem_points_of_mem_trim P I a hiB)).2
    have hrA := high_mono l hiA hrLabel
    exact Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_inter.mpr ⟨hrX, hrA⟩,
        Finset.mem_filter.mpr ⟨hiB, ((mem_high l).mp hrLabel).2⟩⟩
  have hLoss : ((B P I a).filter (fun i => ¬keep i)).card ≤ (X ∩ high l a).card * P.D :=
    (Finset.card_le_card hCover).trans
      (Finset.card_biUnion_le_card_mul (X ∩ high l a) hit P.D
        (fun r _ => HitSpread.degree P.labels (points I P.labels a) P.D (l.tag r)))
  rw [← Finset.card_filter_add_card_filter_not (s := B P I a) keep]
  exact Nat.add_le_add_left hLoss _

theorem degree (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ) (r : β) :
    ((survivors P I a X).filter fun i => r ∈ P.labels i).card ≤ P.D :=
  (Finset.card_le_card (Finset.filter_subset_filter _ (sub P I a X))).trans
    (HitSpread.degree P.labels (points I P.labels a) P.D r)

theorem induced (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ)
    (i : ι) (hi : i ∈ survivors P I a X) : P.labels i ⊆ a :=
  (Finset.mem_filter.mp (mem_points_of_mem_trim P I a (sub P I a X hi))).2

theorem kept (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ)
    (i : ι) (hi : i ∈ survivors P I a X) : high l (P.labels i) ⊆ high l a \ X := by
  intro r hr
  have hd : Disjoint X (high l (P.labels i)) := (Finset.mem_filter.mp hi).2
  exact Finset.mem_sdiff.mpr
    ⟨high_mono l (induced P I a X i hi) hr, fun hrX => Finset.disjoint_left.mp hd hrX hr⟩

theorem original (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ)
    (i : ι) (hi : i ∈ survivors P I a X) : i ∈ I :=
  (Finset.mem_filter.mp (mem_points_of_mem_trim P I a (sub P I a X hi))).1

end BPSW.HitDeletion

#check @BPSW.HitDeletion.sub
#check @BPSW.HitDeletion.loss
#check @BPSW.HitDeletion.degree
#check @BPSW.HitDeletion.induced
#check @BPSW.HitDeletion.kept
#check @BPSW.HitDeletion.original
#print axioms BPSW.HitDeletion.sub
#print axioms BPSW.HitDeletion.loss
#print axioms BPSW.HitDeletion.degree
#print axioms BPSW.HitDeletion.induced
#print axioms BPSW.HitDeletion.kept
#print axioms BPSW.HitDeletion.original
