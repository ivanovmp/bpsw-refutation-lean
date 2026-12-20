import BPSW.MixInput
import Mathlib.Tactic.FieldSimp

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.TestSpectrum BPSW.WordRange

namespace BPSW.SieveMixFee

noncomputable def threshold (Y B J s j : ℕ) : ℝ :=
  1 + (100*(J : ℝ))*(((Y : ℝ)*Y)*(((MixBucket.cap Y B J j : ℝ)*MixBucket.cap Y B J j)*
    (8*32^s/(j : ℝ)^s)))

theorem pos (Y B J s j : ℕ) : 0 < threshold Y B J s j := by
  unfold threshold
  positivity

theorem bound {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ} {l : Labels M}
    {P : Population ι l d} {R : ℕ → ℕ} {r : ∀ a, ℕ → (ZMod (R a))ˣ}
    {T : Finset ℕ} {m J Y B : ℕ} (U : MixSuccess.Input P r T m J)
    (hc : U.C = MixBucket.cap Y B J) (ht : U.t = threshold Y B J P.s)
    (hy : T.card ≤ Y) : (∑ j ∈ Finset.Ioc m J, MixSuccess.fee U j) ≤ 1/100 := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr ((Nat.zero_le m).trans_lt U.lt)
  have hc' : (T.card : ℝ) ≤ Y := Nat.cast_le.mpr hy
  calc
    _ ≤ ∑ _j ∈ Finset.Ioc m J, (1 : ℝ)/(100*J) := by
      apply Finset.sum_le_sum
      intro j _
      let C := ((MixBucket.cap Y B J j : ℝ)*MixBucket.cap Y B J j)*(8*32^P.s/(j : ℝ)^P.s)
      let q := ((Y : ℝ)*Y)*C
      have hNum : ((T.card : ℝ)*T.card)*C ≤ q :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc' hc' (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by dsimp only [C]; positivity)
      rw [MixSuccess.fee, hc, ht]
      change ((T.card : ℝ)*T.card)*C / (1 + (100*(J : ℝ))*q) ≤ _
      have hDen : 0 < 1 + (100*(J : ℝ))*q := pos Y B J P.s j
      refine (div_le_div_of_nonneg_right hNum hDen.le).trans ?_
      apply (div_le_div_iff₀ hDen (by positivity)).mpr
      rw [one_mul, mul_comm q]
      exact le_add_of_nonneg_left zero_le_one
    _ = ((Finset.Ioc m J).card : ℝ) * (1/(100*J)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) * (1/(100*J)) := by
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
      rw [Nat.card_Ioc]
      exact Nat.sub_le _ _
    _ = _ := by field_simp

end BPSW.SieveMixFee

#check @BPSW.SieveMixFee.pos
#check @BPSW.SieveMixFee.bound
#print axioms BPSW.SieveMixFee.pos
#print axioms BPSW.SieveMixFee.bound
