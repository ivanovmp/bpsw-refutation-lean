import BPSW.SieveMixFee
import BPSW.SieveRough
import BPSW.HitPlan

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitTorsion BPSW.SieveRough BPSW.SieveMixFee

namespace BPSW.SieveMixBuild

variable {ι : Type*} [Fintype ι] {d : ℕ} {G : Pool ι d}
    {T : Finset ℕ} {m J Y B z a n V L H : ℕ}

noncomputable def pairs (Y B z n : ℕ) : ℝ :=
  (↑(Y * (B * (2 * (Y / z + 1))) : ℕ) : ℝ) +
    (↑(n+1 : ℕ) : ℝ) * (4 ^ (B+B) * (2 * (Y:ℝ))^2 * (z:ℝ) ^ (-29/100 : ℝ))

noncomputable def price (C : Control V) (d K L H m J s Y B z n : ℕ) :=
  ∑ j ∈ Finset.Ioc m J, (amount C d K L H J j:ℝ) *
    Real.sqrt (pairs Y B z n + threshold Y B J s j)

structure Limits (G : Pool ι d) (m J Y B z n : ℕ) : Prop where
  hz : 1 < z
  hx : G.X ≤ z
  hy : 0 < Y
  width : Y^2 ≤ z^B
  lt : m < J
  max : J ≤ G.qmax
  small : 1000 * Real.log J ≤ Real.log G.X
  lower : 100 * Real.log 2 ≤ Real.log z / 3
  sep : 100 * Real.log G.X ≤ Real.log z
  cover : 23 * Real.log ((2:ℝ)^n * z) / (10 * Real.log G.X) + 1 ≤ (G.X:ℝ)^(1/200:ℝ)
  big : (Y:ℝ)^4 ≤ 2^n * z

theorem build [Nonempty ι] (C : Control V)
    (h : Limits G m J Y B z n) (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) (ht : T.card ≤ Y)
    (hp : price C d G.K L H m J G.s Y B z n ≤ a) :
    ∃ U : MixSuccess.Input (population G) (rep T z) T m J,
      HitTorsion.price C U L H ≤ a ∧
      (∑ j ∈ Finset.Ioc m J, MixSuccess.fee U j) ≤ 1/100 := by
  have hw := data h.hy hT h.hz h.width
  have hl (b : ℕ) (_hb : b ∈ T) (i : ι) :
      (rep T z b ((population G).b i) : ZMod (R T z b)) = (population G).b i :=
    lift T b (G.prime i) ((G.hx i).trans h.hx)
  obtain ⟨U,hc,he,hd⟩ := MixInput.build (P := population G) hw (rep T z) hl
    (fun _ _ _ hp => (mem hp).2.2.2.le) (by exact Nat.zero_lt_of_lt h.hz) h.lt h.max
    h.small (threshold Y B J G.s) (fun _ _ => pos _ _ _ _ _) h.lower h.sep n h.cover h.big
  have hh : MixInput.budget T B Y z n ≤ pairs Y B z n := by
    unfold MixInput.budget pairs
    exact add_le_add (Nat.cast_le.mpr (Nat.mul_le_mul_right _ ht)) le_rfl
  refine ⟨U,?_,SieveMixFee.bound U hc he ht⟩
  apply le_trans _ hp
  unfold HitTorsion.price price
  rw [he]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add (hd.trans hh) le_rfl)) (Nat.cast_nonneg _)

end BPSW.SieveMixBuild

#check @BPSW.SieveMixBuild.build
#print axioms BPSW.SieveMixBuild.build
