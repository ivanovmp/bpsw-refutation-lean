import BPSW.MinorDiscrepancy
import BPSW.MinorAllowedProgression
import BPSW.MinorLowerSum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorSlices


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative

theorem at_row {V : ℕ} {x : ℕ × ℕ} (hx : x ∈ rows V 1) :
    V < x.1 ∧ x.1 ≤ 2*V ∧ 0 < x.2 ∧ x.2 < x.1 := by
  simpa only [one_mul] using (MinorScaledRows.mem (by decide : 0 < 1) x).mp hx

private theorem factor (u v : ℕ) : roots u v =
    (Finset.Icc u (16*u) ×ˢ rows v 1).filter fun g => g.1*g.2.2 ≡ 1 [MOD g.2.1] := by
  ext g
  simp only [roots,rows,denoms,Nat.div_one,Finset.mem_filter,Finset.mem_product,and_assoc]

variable {d : Data} {x : ℕ × ℕ} {W : Finset (Site d)} {f : ℕ → Vec} {u : ℕ}

theorem is_root (hx : x ∈ rows d.V 1) (hu : u ∈ Finset.Icc (U d) (16*U d))
    (hh : MinorAllowedProgression.H (support W) f x.1 x.2 u) :
    (u,x) ∈ roots (U d) d.V ∧ x.1.Coprime x.2 ∧ lines (support W) f u (c (u,x)) := by
  obtain ⟨a,he,hl⟩ := hh
  have hg : (u,x) ∈ roots (U d) d.V := by
    rw [factor]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hx⟩,
      (MinorBezout.modEq_iff _ _ _).mpr ⟨a,he⟩⟩
  refine ⟨hg,(MinorBezout.coprime_iff _ _).mpr ⟨u,a,he⟩,?_⟩
  have hdet := MinorRoot.det (limits d).1 (limits d).2 hg
  have hs : 0 < x.1 := Nat.zero_lt_of_lt (at_row hx).1
  have eq : c (u,x) = a := by
    apply mul_left_cancel₀ (by positivity : (x.1:ℤ) ≠ 0)
    dsimp only at hdet
    omega
  rwa [eq]

noncomputable def hits (d : Data) (W : Finset (Site d)) (f : ℕ → Vec) (x : ℕ × ℕ) : ℝ :=
  ((Finset.Icc (U d) (16*U d)).filter fun i =>
    MinorAllowedProgression.H (support W) f x.1 x.2 i ∧ ∀ a ∈ W, zone d (i,x) a).card

theorem grouped (d : Data) (W : Finset (Site d)) (f : ℕ → Vec) :
    (count d W f:ℝ) = ∑ x ∈ rows d.V 1, hits d W f x := by
  have eq : ((roots (U d) d.V).filter fun g =>
      (∀ a ∈ W, zone d g a) ∧ lines (support W) f g.1 (c g)) =
      (Finset.Icc (U d) (16*U d) ×ˢ rows d.V 1).filter fun g =>
      MinorAllowedProgression.H (support W) f g.2.1 g.2.2 g.1 ∧ ∀ a ∈ W, zone d g a := by
    ext ⟨i,x⟩
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨hg,hz,hl⟩
      have he := MinorRoot.det (limits d).1 (limits d).2 hg
      rw [factor] at hg
      exact ⟨Finset.mem_product.mp (Finset.mem_filter.mp hg).1,⟨_,he,hl⟩,hz⟩
    · rintro ⟨⟨hi,hx⟩,hh,hz⟩
      have hr := is_root hx hi hh
      exact ⟨hr.1,hz,hr.2.2⟩
  rw [count,eq,← Finset.sum_boole,Finset.sum_product,Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [hits,← Finset.sum_boole]

end BPSW.MinorSlices

#check @BPSW.MinorSlices.at_row
#check @BPSW.MinorSlices.is_root
#check @BPSW.MinorSlices.grouped
#print axioms BPSW.MinorSlices.at_row
#print axioms BPSW.MinorSlices.is_root
#print axioms BPSW.MinorSlices.grouped
