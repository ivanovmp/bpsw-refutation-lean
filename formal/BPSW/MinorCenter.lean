import BPSW.MinorRes
import BPSW.MinorBezout

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorCenter


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

theorem pos (d : Data) : 0 < res d := by unfold res; positivity
theorem center_eq {R : ℕ} (hr : 0 < R) (i : ℕ) : center R i = mid R i := by
  unfold center mid MinorHull.node
  push_cast
  field_simp

theorem dot_eq (z : Vec) {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (dot s k z:ℝ) = s*tau z ((k:ℝ)/s) := by
  unfold dot tau
  push_cast
  field_simp

theorem lower {y t : ℝ} (hy : 0 ≤ y) (hh : y ≤ 2) (hl : 1 < y*t) : 1/2 ≤ t := by
  by_contra! h
  nlinarith only [hh,hl,mul_le_mul_of_nonneg_left h.le hy]

variable {d : Data} {a : Site d}

theorem check (ha : primitive a.2) {s k : ℕ} (hc : s.Coprime k) (hu : k ≤ s)
    (hs : 2*res d ≤ s) (ht : 1/2 ≤ tau a.2 ((k:ℝ)/s)) :
    MinorAngular.check 8000 d.b d.y s k a.1 a.2 ↔ testAt d a ((k:ℝ)/s) := by
  have hs' := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 2) (pos d)) hs
  obtain ⟨u,c,he⟩ := (MinorBezout.coprime_iff s k).mp hc
  have hbig : (↑(2^n d.b:ℕ):ℤ) < dot s k a.2 := by
    have hl : ((2^n d.b:ℕ):ℝ) < (dot s k a.2:ℝ) := by
      rw [dot_eq _ hs']
      have h1 : ((2^n d.b:ℕ):ℝ) < res d := by exact_mod_cast threshold d
      have h2 : 2*(res d:ℝ) ≤ s := by exact_mod_cast hs
      linarith only [h1,h2,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg s)]
    exact_mod_cast hl
  have ht' : 1/2 ≤ MinorCompanion.tau a.2 (((k:ℤ):ℝ)/((s:ℤ):ℝ)) := by
    simp only [Int.cast_natCast]
    exact ht
  simpa only [Int.cast_natCast] using MinorAngleTest.test d a ha he
    (by exact_mod_cast hs') (Int.natCast_nonneg k) (by exact_mod_cast hu) ht' hbig

theorem on_grid {t : Point} (hg : t ∈ grid (res d))
    {W : Finset (Site d)} (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) :
    W ⊆ space d t ↔ allTests d W (mid (res d) t.1) (mid (res d) t.2.1) (mid (res d) t.2.2) := by
  obtain ⟨hy,hr⟩ := Finset.mem_product.mp (Finset.mem_product.mp hg).2
  obtain ⟨hy1,hy2⟩ := (edge (pos d) _).mp hy
  have hk := Finset.mem_range.mp hr
  have hc : (2*res d).Coprime (2*t.2.2+1) :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr ⟨_,rfl⟩,
      (Nat.coprime_two_left.mpr (show Odd (2*t.2.2+1) from ⟨_,rfl⟩)).pow_left _⟩
  have hmid : mid (res d) t.2.2 = (↑(2*t.2.2+1:ℕ):ℝ)/↑(2*res d:ℕ) :=
    (center_eq (pos d) _).symm
  rw [Finset.subset_iff]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  simp only [MinorMidpoint.space,Finset.mem_filter,hw ha,true_and,pass,center_eq (pos d)]
  apply and_congr_right
  intro hp
  have hl := lower (zero_lt_one.trans hy1).le hy2 hp.2.2.1
  rw [hmid] at hl ⊢
  exact check (Finset.mem_filter.mp (hw ha)).2.2 hc (by omega) le_rfl hl

end BPSW.MinorCenter

#check @BPSW.MinorCenter.pos
#check @BPSW.MinorCenter.center_eq
#check @BPSW.MinorCenter.dot_eq
#check @BPSW.MinorCenter.lower
#check @BPSW.MinorCenter.check
#check @BPSW.MinorCenter.on_grid
#print axioms BPSW.MinorCenter.pos
#print axioms BPSW.MinorCenter.center_eq
#print axioms BPSW.MinorCenter.dot_eq
#print axioms BPSW.MinorCenter.lower
#print axioms BPSW.MinorCenter.check
#print axioms BPSW.MinorCenter.on_grid
