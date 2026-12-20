import BPSW.MinorProgression
import BPSW.MinorLongStrip

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorCompareLong


open BPSW.MinorAxis BPSW.MinorLongStrip

theorem range_mid {R i : ℕ} (hr : 0 < R) (hi : i ∈ Finset.Ico R (16*R)) :
    1 ≤ mid R i ∧ mid R i ≤ 16 := by
  have hp : 0 < (R:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  rw [mid,MinorHull.node,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [show (R:ℝ) ≤ i by exact_mod_cast hl]
  · linarith only [show (i:ℝ)+1 ≤ 16*R by exact_mod_cast hu]

theorem bound {α : Type*} {U m R : ℕ} (hU : 0 < U) (hm : 0 < m) (hR : 0 < R)
    (D : ℕ → Prop) (hd : ∃ r : ℤ, ∀ i : ℕ, D i ↔ (m:ℤ) ∣ (i:ℤ)-r)
    (W : Finset α) (τ ε b c : α → ℝ) (G : α → Prop)
    (hτ : ∀ a ∈ W, G a → 1/2 ≤ τ a) (hε : ∀ a ∈ W, |ε a| ≤ 1/(R:ℝ)) :
    |(((Finset.Icc U (16*U)).filter (fun i => D i ∧ mask W τ ε b c G ((i:ℝ)/U))).card:ℝ) -
      (U:ℝ)/m/R * (((Finset.Ico R (16*R)).filter
        (fun i => mask W τ (fun _ => 0) b c G (mid R i))).card:ℝ)| ≤
        4+(2+24*(W.card:ℝ))*((U:ℝ)/m/R) := by
  obtain ⟨r,hr⟩ := hd
  let L (x : ℝ) := (1 ≤ x ∧ x ≤ 16) ∧ mask W τ ε b c G x
  have hL : MinorHull.interval L := by
    intro x y z hxy hyz hx hz
    exact ⟨⟨hx.1.1.trans hxy,hyz.trans hz.1.2⟩,
      MinorLongStrip.interval W τ ε b c G hτ x y z hxy hyz hx.2 hz.2⟩
  have h := MinorProgression.bound D hU hm hR r hr L hL (fun _ hx => hx.1)
  have f : (Finset.Icc U (16*U)).filter (fun i => D i ∧ L ((i:ℝ)/U)) =
      (Finset.Icc U (16*U)).filter (fun i => D i ∧ mask W τ ε b c G ((i:ℝ)/U)) := by
    refine Finset.filter_congr fun i hi => ?_
    have hh : 1 ≤ (i:ℝ)/U ∧ (i:ℝ)/U ≤ 16 := by
      rw [le_div_iff₀ (by positivity : 0 < (U:ℝ)),one_mul,div_le_iff₀ (by positivity)]
      exact_mod_cast Finset.mem_Icc.mp hi
    simp only [L,hh,true_and]
  have g : (Finset.Ico R (16*R)).filter (fun j => L (mid R j)) =
      (Finset.Ico R (16*R)).filter (fun j => mask W τ ε b c G (mid R j)) := by
    refine Finset.filter_congr fun i hi => ?_
    simp only [L,range_mid hR hi,true_and]
  have h' : |(((Finset.Icc U (16*U)).filter (fun i => D i ∧ mask W τ ε b c G ((i:ℝ)/U))).card:ℝ) -
      (U:ℝ)/m/R * (((Finset.Ico R (16*R)).filter (fun i => mask W τ ε b c G (mid R i))).card:ℝ)| ≤ 4+2*((U:ℝ)/m/R) := by
    rw [← f,← g]
    convert h using 1
    congr! 7
  refine (abs_sub_le _ _ _).trans (add_le_add h' ?_ |>.trans_eq
    (show 4+2*((U:ℝ)/m/R)+((U:ℝ)/m/R)*(24*(W.card:ℝ)) = _ by ring))
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ U/(m:ℝ)/R)]
  exact mul_le_mul_of_nonneg_left (MinorLongStrip.bound R hR W τ ε b c G hτ hε) (by positivity)

end BPSW.MinorCompareLong

#check @BPSW.MinorCompareLong.range_mid
#check @BPSW.MinorCompareLong.bound
#print axioms BPSW.MinorCompareLong.range_mid
#print axioms BPSW.MinorCompareLong.bound
