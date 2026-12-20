import BPSW.GramProjection
import BPSW.GramSlicePhase
import BPSW.GramLayerSize
import BPSW.GramStripPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramStripRow


open MinorLine GramBasis GramStrip
variable {b : Base} {x y z : Vec}

open GramCuts GramSlicePhase

variable {α N : ℝ} {G m : ℕ} [NeZero G] {ξ : ZMod G}

theorem columns (a : Axis b) (hx : x ∈ b.E) (y : Vec) (ha : 0 < α)
    (hY : 1 ≤ b.Y*α) (hw : b.H a.W = α*b.H x) (ht : |(num b.Δ x a.W:ℝ)| ≤ b.Y*α) :
    (((both b x y).image (col a)).card:ℝ) ≤ 8*b.Y*α := by
  have he (j) (hj : j ∈ (both b x y).image (col a)) : |(j:ℝ)| ≤ 3*b.Y*α := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hc,h1,_⟩ := Finset.mem_filter.mp hz
    have h : |(num b.Δ x z:ℝ)| ≤ b.Y := by exact_mod_cast (show |num b.Δ x z| ≤ (b.Y:ℤ) from h1)
    refine (GramProjection.bound a hx hc ha hw ht).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  refine (GramIntervals.card_diameter _ (show 0 ≤ 6*b.Y*α by positivity) ?_).trans ?_
  · intro i hi j hj
    exact (abs_sub _ _).trans (by linarith only [he i hi,he j hj])
  · linarith only [hY]

theorem diameter (a : Axis b) (hx : x ∈ b.E) (ha : 0 < α) (hN : 1 ≤ N)
    (hw : b.H a.W = α*b.H x) (ht : |(num b.Δ x a.W:ℝ)| ≤ b.Y*α)
    (hp : ∀ z ∈ b.E, |(num b.Δ x z:ℝ)| ≤ 40*N*b.Y) :
    ∀ y ∈ b.E, ∀ z ∈ b.E,
      |(GramStrip.slope a x y:ℝ)-GramStrip.slope a x z| ≤ 100*N*b.Y*α := by
  have he (z) (hz : z ∈ b.E) : |(col a z:ℝ)| ≤ 50*N*b.Y*α := by
    refine (GramProjection.bound a hx (extend b hz) ha hw ht).trans ?_
    have h := le_mul_of_one_le_left (show 0 ≤ (b.Y:ℝ)*α by positivity) hN
    linarith only [h,mul_le_mul_of_nonneg_left (hp z hz) ha.le,show 0 ≤ (b.Y:ℝ)*α by positivity]
  intro y hy z hz
  simp only [GramStrip.slope,Int.cast_sub,sub_sub_sub_cancel_right]
  exact (abs_sub _ _).trans (by linarith only [he y hy,he z hz])

theorem row (a : Axis b) (hx : x ∈ b.E) (ha : 0 < α) (hu : α ≤ 1)
    (hN : 1 ≤ N) (hlo : N^65 ≤ b.Y*α) (hhi : α*N^65 ≤ 1)
    (hw : b.H a.W = α*b.H x) (ht : |(num b.Δ x a.W:ℝ)| ≤ b.Y*α)
    (hp : ∀ z ∈ b.E, |(num b.Δ x z:ℝ)| ≤ 40*N*b.Y)
    (hs : GramBuckets.Separate ξ m) (hm : 2 ≤ m)
    (hm1 : N^64 ≤ m) (hm2 : (m:ℝ)*N^64 ≤ b.Y) (hh : 1+Real.log m ≤ 2*N) :
    (∑ y ∈ b.E, ‖corr b ξ x y‖) ≤ 2^15*(b.Y:ℝ)^2/N^63 := by
  have hY := (one_le_pow₀ hN (n:=65)).trans hlo
  have hY' : 0 < (b.Y:ℝ) :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hY) ha.le
  have hwa : α ≤ b.H a.W := (le_mul_of_one_le_right ha.le (b.short x hx).1.le).trans_eq hw.symm
  have hn := zero_lt_one.trans_le hN
  refine le_trans ?_ (GramStripPrice.bound hN hY' ha hlo hhi hm1 hm2 hh)
  refine GramLayerCost.row b.E (GramStrip.slope a x) (corr b ξ x) hs hm (by positivity)
    (by positivity) (by positivity) (diameter a hx ha hN hw ht hp) ?_ ?_
  · intro t _
    refine GramLayerSize.card a ha hu hwa _ (fun _ hz => extend b (Finset.mem_filter.mp hz).1) ?_
    intro z hz v hv
    have h1 := (Finset.mem_filter.mp hz).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact sub_left_inj.mp (show col a z-col a x = col a v-col a x from h1.trans h2.symm)
  · intro y hy
    refine ⟨_,piece a ξ x y,columns a hx y ha hY hw ht,split_sum a ξ x y,?_⟩
    intro j _
    obtain ⟨c,hc⟩ := progression a ξ hx hy j
    exact ⟨c,(keys a x y j).card,GramLayerSize.keys a ha hu hwa j _
      (fun _ h => (mem_keys.mp h).1),hc⟩

end BPSW.GramStripRow

#check @BPSW.GramStripRow.columns
#check @BPSW.GramStripRow.diameter
#check @BPSW.GramStripRow.row
#print axioms BPSW.GramStripRow.columns
#print axioms BPSW.GramStripRow.diameter
#print axioms BPSW.GramStripRow.row
