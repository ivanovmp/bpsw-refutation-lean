import BPSW.GramStrip
import BPSW.GramGridSize

set_option Elab.async false

open scoped Classical

namespace BPSW.GramPhysicalSpan

open MinorCase (Data l)
open MinorMidpoint (Point grid res)
open MinorEdgeSpacing (height scaleY)
open MinorLine (Vec det)
open GramBasis (num)
open GramStrip (Base)

theorem span (d : Data) : MinorCase.Z d ≤ 10*d.b*2^d.i*2^d.y := by
  let A : ℕ := 2^d.i*2^d.y
  have hA : 0 < A := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hb : 0 < d.b := (by decide : 0 < (2:ℕ)^28).trans_le d.hb
  have hq := (GramGridSize.parameters d).1
  have h₂ : 2 ≤ 2*d.b*A := calc
    _ = 2*1 := rfl
    _ ≤ 2*(d.b*A) := Nat.mul_le_mul_left _ (Nat.mul_pos hb hA)
    _ = _ := (mul_assoc _ _ _).symm
  change 8*(l d+1)*A+2 ≤ _
  calc
    _ ≤ 8*d.b*A+2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq)) _
    _ ≤ 8*d.b*A+2*d.b*A := Nat.add_le_add_left h₂ _
    _ = _ := by unfold A; ring

private theorem scale_gt_one {d : Data} {t : Point} (ht : t ∈ grid (res d)) :
    1 < scaleY d t := by
  have hy := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
  change 1 < MinorMidpoint.center (res d) t.2.1
  rw [MinorCenter.center_eq (MinorCenter.pos d)]
  exact ((MinorAxis.edge (MinorCenter.pos d) t.2.1).mp hy).1

theorem bound {d : Data} {t : Point} (ht : t ∈ grid (res d)) (b : Base)
    (hΔ : 2^d.i ≤ b.Δ) (hY : b.Y = 2^d.y) (hZ : b.Z = MinorCase.Z d)
    (hH : b.H = height d t) {x z : Vec} (hx : x ∈ b.E) (hz : z ∈ b.E) :
    |(num b.Δ x z:ℝ)| ≤ 40*(d.b:ℝ)*b.Y := by
  have hid : scaleY d t*(det x z:ℝ) = b.H x*(z.2:ℝ)-b.H z*(x.2:ℝ) := by
    rw [hH]
    simp only [height, MinorDirection.L, MinorCompanion.tau, det, Int.cast_sub, Int.cast_mul]
    ring
  have hclip (u : Vec) (hu : u ∈ b.E) : |(u.2:ℝ)| ≤ (b.Z:ℝ) := by
    have hab : |u.2| ≤ (b.Z:ℤ) :=
      abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp (b.clip u hu)).2)
    exact_mod_cast hab
  have hprod (u v : Vec) (hu : u ∈ b.E) (hv : v ∈ b.E) :
      |b.H u*(v.2:ℝ)| ≤ 2*(b.Z:ℝ) := by
    rw [abs_mul, abs_of_pos (zero_lt_one.trans (b.short u hu).1)]
    exact mul_le_mul (b.short u hu).2 (hclip v hv) (abs_nonneg _) (by norm_num)
  have hσ := scale_gt_one ht
  have hdet : |(det x z:ℝ)| ≤ 4*(b.Z:ℝ) := calc
    _ = 1*|(det x z:ℝ)| := (one_mul _).symm
    _ ≤ scaleY d t*|(det x z:ℝ)| := mul_le_mul_of_nonneg_right hσ.le (abs_nonneg _)
    _ = |scaleY d t*(det x z:ℝ)| := by rw [abs_mul, abs_of_pos (zero_lt_one.trans hσ)]
    _ = |b.H x*(z.2:ℝ)-b.H z*(x.2:ℝ)| := by rw [hid]
    _ ≤ |b.H x*(z.2:ℝ)| + |b.H z*(x.2:ℝ)| := abs_sub _ _
    _ ≤ 2*(b.Z:ℝ)+2*(b.Z:ℝ) := add_le_add (hprod x z hx hz) (hprod z x hz hx)
    _ = _ := by ring
  have hmul : (b.Δ:ℝ)*(num b.Δ x z:ℝ) = (det x z:ℝ) := by
    exact_mod_cast GramBasis.mul_num (b.dvd x hx z hz)
  have hΔ' : 0 < (b.Δ:ℝ) := by exact_mod_cast b.hΔ
  have hΔ'' : (↑(2^d.i:ℕ):ℝ) ≤ b.Δ := by exact_mod_cast hΔ
  have hspan : (b.Z:ℝ) ≤ 10*(d.b:ℝ)*(↑(2^d.i:ℕ):ℝ)*b.Y := by
    rw [hZ, hY]
    exact_mod_cast span d
  apply le_of_mul_le_mul_right _ hΔ'
  calc
    _ = |(det x z:ℝ)| := by rw [← hmul, abs_mul, abs_of_pos hΔ', mul_comm]
    _ ≤ 4*(b.Z:ℝ) := hdet
    _ ≤ 4*(10*(d.b:ℝ)*(↑(2^d.i:ℕ):ℝ)*b.Y) := mul_le_mul_of_nonneg_left hspan (by norm_num)
    _ = (40*(d.b:ℝ)*b.Y)*(↑(2^d.i:ℕ):ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hΔ'' (by positivity)

end BPSW.GramPhysicalSpan

#check @BPSW.GramPhysicalSpan.span
#print axioms BPSW.GramPhysicalSpan.span
#check @BPSW.GramPhysicalSpan.bound
#print axioms BPSW.GramPhysicalSpan.bound
