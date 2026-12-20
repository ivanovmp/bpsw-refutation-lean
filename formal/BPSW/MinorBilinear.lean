import BPSW.MinorReturn
import BPSW.MinorSaving

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorBilinear


open BPSW.MinorAction BPSW.MinorNear BPSW.MinorSupport BPSW.MinorReturn
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {P : α → Pos} {U H b V j : ℕ}
  {w : ℝ} {f g : α → ℂ} {F : Pos → ℂ}

theorem bound (h : Geometry E K P U H) (hs : MinorAction.Symm E K)
    (hw : 0 ≤ w) (hb : 1 ≤ b) (hV : 0 < V) (hn : 32 ≤ 2*2^j)
    (hH : 1 ≤ H) (hpow : H^2 ≤ 2^(2*2^j))
    (hf : ∀ x ∈ E, f x = F (P x)) (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ (b:ℝ)^4)
    (he : energy E w f ≤ 16*(U:ℝ)*V*b^8) (hg : energy E w g ≤ 16*(U:ℝ)*V*b^8)
    (hm : moment E K P w (2^j)*(b:ℝ)^(26*(2*2^j)) ≤ 16*(U:ℝ)*V) :
    ‖form E w f (act E K g)‖ ≤ 64*(U:ℝ)*V/b^18 := by
  have hU := h.pos
  exact MinorSaving.bound (norm_nonneg _) (Finset.sum_nonneg fun _ _ => nonneg hw _ _)
    hb hU hV hn rfl hH hpow hm (contract h hs hw (by positivity) hf hB he hg j)

end BPSW.MinorBilinear

#check @BPSW.MinorBilinear.bound
#print axioms BPSW.MinorBilinear.bound
