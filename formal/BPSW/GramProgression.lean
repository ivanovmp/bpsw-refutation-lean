import BPSW.ArcOrtho
import BPSW.ArcSin
import Mathlib.Data.ZMod.ValMinAbs

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramProgression


variable {G : ℕ} [NeZero G]

noncomputable def phase (ξ : ZMod G) (h : ℤ) := ZMod.stdAddChar (ξ*(h:ZMod G))
def rem (ξ : ZMod G) (h : ℤ) := (ξ*(h:ZMod G)).valMinAbs
def bin (d : ℕ) (ξ : ZMod G) (h : ℤ) := 2*d*(rem ξ h).natAbs / G
noncomputable def fee (d : ℕ) (A : ℝ) (j : ℕ) := if j = 0 then A else (d:ℝ)/j

theorem norm_phase (ξ : ZMod G) (h : ℤ) : ‖phase ξ h‖ = 1 := ArcOrtho.norm_char _

theorem norm_sum (ξ : ZMod G) (h a : ℤ) (M : ℕ) :
    ‖∑ j ∈ Finset.range M, phase ξ (a+h*j)‖ =
    ‖∑ j ∈ Finset.range M,
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((rem ξ h:ℝ)/G:ℝ):ℂ)*(j:ℂ))‖ := by
  have he (j : ℕ) : phase ξ (a+h*j) = phase ξ a *
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((rem ξ h:ℝ)/G:ℝ):ℂ)*(j:ℂ)) := by
    unfold phase
    rw [Int.cast_add,mul_add,AddChar.map_add_eq_mul]
    congr 1
    have hj : ξ*((↑(h*j:ℤ)):ZMod G) = (↑(rem ξ h*j:ℤ):ZMod G) := by
      rw [Int.cast_mul,← mul_assoc,Int.cast_mul,rem,ZMod.coe_valMinAbs]
    rw [hj,ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [← Finset.mul_sum,norm_mul,norm_phase,one_mul]

theorem weighted (ξ : ZMod G) (h a : ℤ) (M : ℕ) :
    2*((rem ξ h).natAbs:ℝ)*‖∑ j ∈ Finset.range M, phase ξ (a+h*j)‖ ≤ (G:ℝ) := by
  have hG : 0 < (G:ℝ) := by exact_mod_cast NeZero.pos G
  have he : |(rem ξ h:ℝ)/G| = ((rem ξ h).natAbs:ℝ)/G := by
    rw [abs_div, abs_of_pos hG,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  have ht : |(rem ξ h:ℝ)/G| ≤ 1/2 := by
    rw [he,div_le_div_iff₀ hG (by norm_num : (0:ℝ)<2),one_mul]
    exact_mod_cast Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mp
      (ZMod.natAbs_valMinAbs_le (ξ*(h:ZMod G)))
  have hh := ArcSin.weighted ht M
  rw [he,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hG,one_mul] at hh
  rw [norm_sum]
  exact hh

theorem bound {A : ℝ} {M : ℕ} (hM : (M:ℝ) ≤ A) (d : ℕ) (ξ : ZMod G) (h a : ℤ) :
    ‖∑ j ∈ Finset.range M, phase ξ (a+h*j)‖ ≤ fee d A (bin d ξ h) := by
  unfold fee
  split
  · rw [norm_sum]
    exact (ArcSin.length _ _).trans hM
  next hj =>
    have hG : 0 < (G:ℝ) := by exact_mod_cast NeZero.pos G
    have hb : (bin d ξ h:ℝ)*G ≤ 2*(d:ℝ)*(rem ξ h).natAbs := by
      exact_mod_cast Nat.div_mul_le_self (2*d*(rem ξ h).natAbs) G
    apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))).mpr
    apply le_of_mul_le_mul_right _ hG
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
    rw [show 2*(d:ℝ)*(rem ξ h).natAbs = (d:ℝ)*(2*(rem ξ h).natAbs) by ring,
        mul_left_comm,mul_comm _ (2*_:ℝ)]
    exact mul_le_mul_of_nonneg_left (weighted ξ h a M) (Nat.cast_nonneg _)

end BPSW.GramProgression

#check @BPSW.GramProgression.norm_phase
#check @BPSW.GramProgression.norm_sum
#check @BPSW.GramProgression.weighted
#check @BPSW.GramProgression.bound
#print axioms BPSW.GramProgression.norm_phase
#print axioms BPSW.GramProgression.norm_sum
#print axioms BPSW.GramProgression.weighted
#print axioms BPSW.GramProgression.bound
