import BPSW.WideFee
import BPSW.WideCutoff
import BPSW.WideBlocks
import BPSW.WideShort
import BPSW.WideTail
import BPSW.BalanceSlot

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.WideGoal


open Filter BPSW.WideLate BPSW.TwistPrice BPSW.TwistTarget
open BPSW.WideBlocks BPSW.WideDiff

def Dyadic : Prop := ∀ D : ℕ, 1 ≤ D → ∀ᶠ b : ℕ in atTop,
  ∀ (q : ℕ) [NeZero q], q ≤ b^64 → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ z : ℂ, |z.re-1| ≤ 4*radius D b → |z.im|+3 ≤ (2:ℝ)^(2*b+3) →
    ∀ j : ℕ, start D b ≤ j → j ≤ 5*b → (2:ℝ)^j ≤ |z.im|^3 →
      ‖total χ z (2^j)‖ ≤ 5*(↑((2:ℕ)^j):ℝ)/(2:ℝ)^(u D b)

private theorem final_price {b : ℕ} (hb : 64 ≤ b) :
    2*(b:ℝ)*Real.sqrt b + 1 + (b:ℝ)*Real.sqrt b + 16 ≤ (b:ℝ)^2 := by
  have hb' : (64:ℝ) ≤ b := by exact_mod_cast hb
  have hs : Real.sqrt b ≤ (b:ℝ)/8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b : (0:ℝ) ≤ b)]

theorem wide (h : Dyadic) : Wide := by
  intro D hD
  filter_upwards [h D hD,WideLate.eventual hD] with b hdy ht
  obtain ⟨hb,hl,he,h5,hN,_,_,_,hr⟩ := ht
  obtain ⟨ha,hinit,hprice⟩ := WideFee.price hD hb hl he
  obtain ⟨h₁,h₂,hi,_,_⟩ := TwistPrice.size hD (by omega : 2 ≤ b) hl
  have hpos : 0 < radius D b := by unfold TwistPrice.scale at h₂; linarith
  intro q hq hq' χ hχ z hz hT hn
  have ht' : |z.im|+3 ≤ (2:ℝ)^(2*b+3) := by
    unfold height at hT
    rw [pow_add,pow_mul',show (2:ℝ)^3 = 8 by norm_num]
    have hu : 1 ≤ ((2:ℝ)^b)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    linarith
  obtain ⟨m,hm,hm',hcut,hbig⟩ :=
    WideCutoff.exists_index hb h5 (NeZero.pos q) hq' hN (abs_nonneg _) ht'
  have hu := WideBlocks.bound (χ:=χ) hb hm hm' hz hprice (fun j hj hj' =>
    hdy q hq' χ hχ z hz ht' j hj (by omega) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      hj'.le).trans (hbig (hj.trans_lt hj'))))
  have hone : χ ≠ 1 ∨ z ≠ 1 := hn.imp_right fun h' h'' => by
    rw [h'',sub_self,norm_zero] at h'
    exact hpos.not_ge h'
  have hP (h' : χ = 1) := WideShort.pole hb hm hz hpos hr hi
    (hn.resolve_left (not_not.mpr h')) hinit hbig
  refine (WideTail.bound hχ (hz.trans hr) hone hcut (by positivity) hP).trans ?_
  have hi' := WideShort.initial χ hb ha hz hinit
  linarith only [hu,hi',final_price hb]

theorem not_correct_ss (h : Dyadic) (hm : SignedGoal.Minor) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  BalanceSlot.not_correct_ss (wide h) hm

end BPSW.WideGoal

#check @BPSW.WideGoal.wide
#check @BPSW.WideGoal.not_correct_ss
#print axioms BPSW.WideGoal.wide
#print axioms BPSW.WideGoal.not_correct_ss
