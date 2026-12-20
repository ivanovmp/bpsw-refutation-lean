import BPSW.GramCuts
import BPSW.GramProgression

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramSlicePhase


open MinorLine GramBasis GramStrip
variable {b : Base} {x y z : Vec}

open BPSW.GramProgression BPSW.GramCuts
open scoped ComplexConjugate
variable {G : ℕ} [NeZero G]

noncomputable def K (b : Base) (ξ : ZMod G) (x y : Vec) :=
  if close b x y then phase ξ (num b.Δ x y) else 0

noncomputable def corr (b : Base) (ξ : ZMod G) (x y : Vec) :=
  ∑ z ∈ cols b, K b ξ x z * conj (K b ξ y z)

noncomputable def piece (a : Axis b) (ξ : ZMod G) (x y : Vec) (j : ℤ) :=
  ∑ z ∈ slice a x y j, phase ξ (num b.Δ x z-num b.Δ y z)

theorem corr_eq (b : Base) (ξ : ZMod G) (x y : Vec) :
    corr b ξ x y = ∑ z ∈ both b x y, phase ξ (num b.Δ x z-num b.Δ y z) := by
  rw [corr,both,Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hx : close b x z
  · by_cases hy : close b y z
    · simp only [K,if_pos hx,if_pos hy,if_pos (And.intro hx hy),phase,Int.cast_sub,mul_sub]
      rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
    · simp [K,hy]
  · simp [K,hx]

theorem split_sum (a : Axis b) (ξ : ZMod G) (x y : Vec) :
    corr b ξ x y = ∑ j ∈ (both b x y).image (col a), piece a ξ x y j := by
  have hm : Set.MapsTo (col a) (both b x y) ((both b x y).image (col a)) :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [corr_eq]
  exact (Finset.sum_fiberwise_of_maps_to hm (fun z =>
    phase ξ (num b.Δ x z-num b.Δ y z))).symm

theorem progression (a : Axis b) (ξ : ZMod G) (hx : x ∈ b.E) (hy : y ∈ b.E) (j : ℤ) :
    ∃ c : ℤ, piece a ξ x y j =
      ∑ i ∈ Finset.range (keys a x y j).card, phase ξ (c+GramStrip.slope a x y*i) := by
  let C := j*num b.Δ x a.V-j*num b.Δ y a.V
  let f (i : ℤ) := phase ξ (C+GramStrip.slope a x y*i)
  have hf : piece a ξ x y j = ∑ i ∈ keys a x y j, f i := by
    refine Finset.sum_bij' (fun z _ => idx a z) (fun i _ => pt a i j) ?_ ?_ ?_ ?_ ?_
    · exact fun _ h => Finset.mem_image_of_mem _ h
    · exact fun i hi => mem_slice.mpr ⟨mem_keys.mp hi,(key a i j).2⟩
    · intro z hz
      obtain ⟨h,hj⟩ := mem_slice.mp hz
      rw [← hj,recover a h.1]
    · exact fun i _ => (key a i j).1
    · intro z hz
      obtain ⟨h,hj⟩ := mem_slice.mp hz
      have he : z = pt a (idx a z) j := by rw [← hj,recover a h.1]
      unfold f
      apply congrArg (phase ξ)
      conv_lhs => rw [he,affine a hx,affine a hy]
      unfold C GramStrip.slope
      ring
  obtain ⟨l,hl⟩ := GramConvex.sum_range (between a hx hy j) f
  refine ⟨C+GramStrip.slope a x y*l,?_⟩
  rw [hf,hl]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold f
  apply congrArg (phase ξ)
  ring

end BPSW.GramSlicePhase

#check @BPSW.GramSlicePhase.corr_eq
#check @BPSW.GramSlicePhase.split_sum
#check @BPSW.GramSlicePhase.progression
#print axioms BPSW.GramSlicePhase.corr_eq
#print axioms BPSW.GramSlicePhase.split_sum
#print axioms BPSW.GramSlicePhase.progression
