import BPSW.GramTagLift
import BPSW.GramCauchy

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramRaw


open MinorLine GramBasis GramPhysical GramProgression GramTransform
open MinorMidpoint MinorCase
open scoped ComplexConjugate
variable {d : Data} {t : Point} {E : Finset Vec} {Δ : ℕ}

open GramTagLift

theorem bound (ht : t ∈ grid (res d)) (h : Valid d t E Δ) (T : Finset ℕ)
    (hT : ∀ c ∈ T, c < ArcTask.modulus d.b) (u v : Index → ℂ) :
    ‖∑ x ∈ E ×ˢ T, ∑ y ∈ E ×ˢ T, conj (u x)*raw d Δ x y*v y‖^2 ≤
      rate d*(∑ x ∈ E ×ˢ T, ‖u x‖^2)*(∑ y ∈ E ×ˢ T, ‖v y‖^2) := by
  let G := ArcTask.modulus d.b
  let M (w : Index → ℂ) (ξ : ZMod G) := ∑ z ∈ E, ‖ft T (fun c => w (z,c)) ξ‖^2
  let P (w : Index → ℂ) := ∑ x ∈ E ×ˢ T, ‖w x‖^2
  have hn (w) (ξ) : 0 ≤ M w ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb (w) : (∑ ξ ∈ minor d, M w ξ) ≤ (G:ℝ)*P w := by
    unfold P
    rw [Finset.sum_product]
    exact GramTransform.bound E T hT (minor d) (fun x c => w (x,c))
  have hr : 0 ≤ rate d := by unfold rate; positivity
  have hh := GramCauchy.sum (minor d) (one d Δ E T u v) (M u) (M v) hr
    (fun ξ _ => hn u ξ) (fun ξ _ => hn v ξ) (fun ξ hξ =>
      GramPhysical.bound ht h ξ (Finset.mem_sdiff.mp hξ).2
        (fun x => ft T (fun c => u (x,c)) ξ) (fun x => ft T (fun c => v (x,c)) ξ))
  have hp : 0 ≤ (G:ℝ)*P u :=
    le_trans (Finset.sum_nonneg fun i _ => hn u i) (hb u)
  have hG : 0 < (G:ℝ) := by exact_mod_cast (NeZero.pos G)
  rw [GramTagLift.identity,norm_div,Complex.norm_natCast,div_pow]
  apply (div_le_iff₀ (pow_pos hG 2)).mpr
  refine hh.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb u) hr) (hb v)
    (Finset.sum_nonneg fun i _ => hn v i) (mul_nonneg hr hp)).trans_eq ?_
  change rate d*((G:ℝ)*P u)*((G:ℝ)*P v) = rate d*P u*P v*(G:ℝ)^2
  ring

end BPSW.GramRaw

#check @BPSW.GramRaw.bound
#print axioms BPSW.GramRaw.bound
