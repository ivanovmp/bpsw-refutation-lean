import BPSW.MasterRelay

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterPlacement

open MasterCrt MasterTag MasterRelay
variable {S T P : Finset ℕ}

/-- The coordinates to exclude when counting the high positions. -/
def excluded (S T : Finset ℕ) : Finset ↥T :=
  Finset.univ.filter fun q => q.val ∉ S

theorem excluded_le (hsub : T ⊆ S ∪ P) : (excluded S T).card ≤ P.card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro q hq
    exact (Finset.mem_union.mp (hsub q.property)).resolve_left (Finset.mem_filter.mp hq).2
  · exact Subtype.val_injective.injOn

/-- CRT realizes the projection data for a retained label set T.
The chosen arithmetic representatives are constrained only on F. -/
noncomputable def place (hS : Primes S) (hP : Primes P) (hT : Primes T)
    (hd : Disjoint S P) (hsub : T ⊆ S ∪ P)
    (F X sel : Finset ℕ) (D : ℕ)
    (hsize : T.card ≤ D) (hsel : S ∩ T ⊆ sel) (havoid : Disjoint X (S ∩ T))
    (b : ℕ → (ZMod (modulus S))ˣ) (v : ℕ → (ZMod (modulus P))ˣ)
    (y : ℕ → (ZMod (modulus T))ˣ)
    (hb : ∀ i ∈ F, (b i : ZMod (modulus S)) = i)
    (hv : ∀ i ∈ F, (v i : ZMod (modulus P)) = i)
    (hy : ∀ i ∈ F, (y i : ZMod (modulus T)) = i) :
    Placement F b v (includeAt hS) (fun q : ↥T => q.val) (split hT).symm y X sel D
      (excluded S T) where
  left := relay hS hT
  right := relay hP hT
  full := S ∩ T
  inj := Subtype.val_injective
  size := (Finset.card_le_card Finset.inter_subset_right).trans hsize
  sub := hsel
  avoid := fun _ h => Finset.disjoint_left.mp havoid h
  keep := by
    intro i hi
    have hh : i.val ∈ S := by simpa [excluded] using hi
    exact Finset.mem_inter.mpr ⟨hh, i.property⟩
  axis_eq := by
    intro i hi
    exact relay_axis hS hT i (by simpa [excluded] using hi)
  off := relay_off hS hT
  points := fun k hk =>
    point hS hP hT hd hsub _ _ _ k (hb k hk) (hv k hk) (hy k hk)

/-- When exactly the selected non-prefix labels outside X remain,
the set-theoretic hypotheses used by place follow directly. -/
theorem deletion (hd : Disjoint S P) {sel : Finset ℕ} (hsel : sel ⊆ S) (X : Finset ℕ) :
    P ∪ (sel \ X) ⊆ S ∪ P ∧ S ∩ (P ∪ (sel \ X)) ⊆ sel ∧
      Disjoint X (S ∩ (P ∪ (sel \ X))) := by
  have he : S ∩ (P ∪ (sel \ X)) = sel \ X := by
    rw [Finset.inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hd,
      Finset.empty_union, Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans hsel)]
  rw [he]
  refine ⟨?_, Finset.sdiff_subset, Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h').2 h⟩
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ (hsel (Finset.mem_sdiff.mp h).1)

end BPSW.MasterPlacement
#check @BPSW.MasterPlacement.excluded_le
#print axioms BPSW.MasterPlacement.excluded_le
#check @BPSW.MasterPlacement.place
#print axioms BPSW.MasterPlacement.place
#check @BPSW.MasterPlacement.deletion
#print axioms BPSW.MasterPlacement.deletion
