import BPSW.MinorFrame
import BPSW.MinorNear

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open BPSW.MinorRoot BPSW.MinorFrame

namespace BPSW.MinorFrameBox

theorem coords {U V D : ℕ} {g : Root} (hU : 0 < U) (hV : 0 < V)
    (hg : g ∈ roots U V) (x : ℕ × ℕ) (hx : x.2 ≤ 2*V)
    (hdet : (MinorNear.det (g.1,g.2.1) x).natAbs ≤ D) :
    (back g ((x.1:ℤ),(x.2:ℤ))).1.natAbs ≤ D+2 ∧
      (back g ((x.1:ℤ),(x.2:ℤ))).2.natAbs ≤ D+2 := by
  let w := back g ((x.1:ℤ),(x.2:ℤ))
  obtain ⟨hrange, hd, _⟩ := Finset.mem_filter.mp hg
  have hs := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hrange).2).1).1
  have hact : act g w = ((x.1:ℤ),(x.2:ℤ)) := act_back hU hV hg _
  have hrow := congrArg (fun z : MinorLine.Vec => z.2) hact
  change (g.2.1:ℤ)*w.1 + (g.2.2:ℤ)*w.2 = (x.2:ℤ) at hrow
  have hw₂ : w.2 = MinorNear.det (g.1,g.2.1) x := by
    dsimp [w, back, MinorNear.det]
    ring
  have hb₂ : w.2.natAbs ≤ D := by rwa [hw₂]
  have he : (g.2.1:ℤ)*w.1 = (x.2:ℤ) + (-(g.2.2:ℤ))*w.2 := by
    linear_combination hrow
  have htri : g.2.1*w.1.natAbs ≤ x.2 + g.2.2*w.2.natAbs := by
    have ht := Int.natAbs_add_le (x.2:ℤ) ((-(g.2.2:ℤ))*w.2)
    rw [← he] at ht
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] using ht
  refine ⟨?_, hb₂.trans (by omega)⟩
  apply Nat.le_of_mul_le_mul_left _ (hV.trans hs)
  calc
    _ ≤ x.2 + g.2.2*w.2.natAbs := htri
    _ ≤ 2*g.2.1 + g.2.1*D :=
      Nat.add_le_add (hx.trans (Nat.mul_le_mul_left _ hs.le)) (Nat.mul_le_mul hd.le hb₂)
    _ = _ := by ring

theorem short {V H q : ℕ} (x y : ℕ × ℕ) (hv : 0 < V)
    (hx : x.2 ≤ 2*V) (hy : y.2 ≤ 2*V)
    (hn : MinorNear.Near V H q x.swap y.swap) : (MinorNear.det y x).natAbs ≤ 8*q*H := by
  have he : MinorNear.det x.swap y.swap = MinorNear.det y x := by
    dsimp [MinorNear.det, Prod.swap]
    ring
  unfold MinorNear.Near at hn
  rw [he] at hn
  apply Nat.le_of_mul_le_mul_left _ (show 0 < V^2 from Nat.pow_pos hv)
  calc
    _ ≤ 2*q*H*x.2*y.2 := hn
    _ ≤ 2*q*H*(2*V)*(2*V) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy
    _ = _ := by ring

end BPSW.MinorFrameBox

#check @BPSW.MinorFrameBox.coords
#check @BPSW.MinorFrameBox.short
#print axioms BPSW.MinorFrameBox.coords
#print axioms BPSW.MinorFrameBox.short
