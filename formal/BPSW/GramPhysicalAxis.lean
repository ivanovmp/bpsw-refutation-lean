import BPSW.GramStrip
import BPSW.GramGridSize

set_option Elab.async false

open scoped Classical

namespace BPSW.GramPhysicalAxis

open MinorCase (Data)
open MinorMidpoint (Point Site grid res space)
open MinorMarkedGrid (s k)
open MinorLine (Vec det dot)
open MinorArray (Pick total)
open MinorTarget (width)
open MinorEdgeSpacing (height scaleY)
open GramBasis (num point)
open GramStrip (Base Axis)
open GramShortVector (L D)

private theorem axis_from_basis {b : Base} {z : Vec} (hz : z ∈ b.E)
    {w v r : Vec} (hw : det z w = 1) (hr : det v r = 1) :
    ∃ a : Axis b, a.W = point z w v.1 ((b.Δ:ℤ)*v.2) ∧ num b.Δ z a.W = v.2 := by
  let W := point z w v.1 ((b.Δ:ℤ)*v.2)
  let V := point z w r.1 ((b.Δ:ℤ)*r.2)
  have he : det W V = (b.Δ:ℤ) := calc
    _ = (b.Δ:ℤ)*det z w*det v r := by simp only [W, V, point, det]; ring
    _ = _ := by rw [hw, hr, mul_one, mul_one]
  have hdiv (x : Vec) (hx : x ∈ GramStrip.cols b) := (GramStrip.mem.mp hx).2.2 z hz
  let a : Axis b :=
    ⟨W,V,he,fun x hx => GramBasis.in_lattice (hdiv x hx) w v,
      fun x hx => GramBasis.in_lattice (hdiv x hx) w r⟩
  have hnum : det z W = (b.Δ:ℤ)*v.2 := calc
    _ = (b.Δ:ℤ)*v.2*det z w := by simp only [W, point, det]; ring
    _ = _ := by rw [hw, mul_one]
  refine ⟨a,rfl,?_⟩
  change num b.Δ z W = v.2
  rw [num, hnum, Int.mul_ediv_cancel_left _ (by exact_mod_cast b.hΔ.ne')]

private theorem height_eq (d : Data) (t : Point) (z : Vec) :
    height d t z = scaleY d t * ((dot (s d) (k t) z:ℝ)/(s d:ℝ)) := by
  have hs : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
  have hs' : 0 < (s d:ℝ) := by exact_mod_cast hs
  change scaleY d t * MinorMidpoint.tau z ((k t:ℝ)/(s d:ℝ)) = _
  rw [MinorCenter.dot_eq _ hs, mul_div_cancel_left₀ _ hs'.ne']

theorem exists_axis {d : Data} {t : Point} {x : Site d}
    (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (q : Pick d.I (width d.b+1)) (b : Base)
    (hΔ : b.Δ = total (MinorMenu.drop x.1 q)) (hY : b.Y = 2^d.y)
    (hH : b.H = height d t) (hxe : x.2 ∈ b.E) :
    ∃ (a : Axis b) (α : ℝ), 0 < α ∧ α ≤ 1 ∧ (d.b:ℝ)^65 ≤ b.Y*α ∧
      α*(d.b:ℝ)^65 ≤ 1 ∧ b.H a.W = α*b.H x.2 ∧ |(num b.Δ x.2 a.W:ℝ)| ≤ b.Y*α := by
  obtain ⟨w, hw, _⟩ := MinorCompanion.exists_companion x.2 (MinorEdgeSpacing.prim hx)
  obtain ⟨v, hv, hv₂, hvlo, hvhi⟩ := GramShortVector.exists_short ht hx q w hw
  obtain ⟨r, hr, _⟩ := MinorCompanion.exists_companion v hv
  obtain ⟨a, haW, hanum⟩ := axis_from_basis hxe hw hr
  let S := dot (s d) (k t) x.2
  let T := (b.Δ:ℤ)*dot (s d) (k t) w
  let U := S*v.1+T*v.2
  let α := (U:ℝ)/(S:ℝ)
  have hs : 0 < S := (Nat.cast_nonneg _).trans_lt (MinorMarkedGrid.lower ht hx)
  have hs' : 0 < (S:ℝ) := by exact_mod_cast hs
  have hlo : (S:ℝ) < (D d:ℝ)*(U:ℝ) := by
    exact_mod_cast (show S < (D d:ℤ)*U by simpa only [U, S, T, hΔ] using hvlo)
  have hhi : (L d:ℝ)*(U:ℝ) ≤ S := by
    exact_mod_cast (show (L d:ℤ)*U ≤ S by simpa only [U, S, T, hΔ] using hvhi)
  have hαD : (1:ℝ) < (D d:ℝ)*α := by
    dsimp only [α]
    rw [← mul_div_assoc, lt_div_iff₀ hs', one_mul]
    exact hlo
  have hαL : (L d:ℝ)*α ≤ 1 := by
    dsimp only [α]
    rw [← mul_div_assoc, div_le_iff₀ hs', one_mul]
    exact hhi
  have ha : 0 < α := by
    by_contra! hn
    exact (not_le_of_gt hαD) ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn).trans zero_le_one)
  have hL₁ : (1:ℝ) ≤ L d := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1 ≤ L d)
  have ha₁ : α ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hL₁ ha.le
    rw [one_mul] at hh
    exact hh.trans hαL
  obtain ⟨_, _, _, hLD, hL, _⟩ := GramGridSize.parameters d
  have hLD' : (L d:ℝ)*(D d:ℝ) ≤ b.Y := by rw [hY]; exact_mod_cast hLD
  have hL' : (d.b:ℝ)^65 ≤ L d := by exact_mod_cast hL
  have hLY : (L d:ℝ) ≤ b.Y*α := calc
    _ = (L d:ℝ)*1 := (mul_one _).symm
    _ ≤ (L d:ℝ)*((D d:ℝ)*α) := mul_le_mul_of_nonneg_left hαD.le (Nat.cast_nonneg _)
    _ = ((L d:ℝ)*(D d:ℝ))*α := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hLD' ha.le
  refine ⟨a,α,ha,ha₁,hL'.trans hLY,?_,?_,?_⟩
  · rw [mul_comm α]
    exact (mul_le_mul_of_nonneg_right hL' ha.le).trans hαL
  · have hdot : dot (s d) (k t) a.W = U := by
      rw [haW]
      simp only [dot, point, U, S, T]
      ring
    rw [hH, height_eq, height_eq, hdot]
    change scaleY d t * ((U:ℝ)/(s d:ℝ)) = α * (scaleY d t * ((S:ℝ)/(s d:ℝ)))
    dsimp only [α]
    have hp : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
    have hp' : 0 < (s d:ℝ) := by exact_mod_cast hp
    field_simp [hs'.ne', hp'.ne']
  · rw [hanum]
    exact (by exact_mod_cast hv₂ : |(v.2:ℝ)| ≤ (L d:ℝ)).trans hLY

end BPSW.GramPhysicalAxis

#check @BPSW.GramPhysicalAxis.exists_axis
#print axioms BPSW.GramPhysicalAxis.exists_axis
