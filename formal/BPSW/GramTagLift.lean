import BPSW.GramPhysical
import BPSW.GramTransform

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramTagLift


open MinorLine GramBasis GramPhysical GramProgression GramTransform
open MinorMidpoint MinorCase
open scoped ComplexConjugate
variable {d : Data} {t : Point} {E : Finset Vec} {Δ : ℕ}
abbrev Index := Vec × ℕ

noncomputable def raw (d : Data) (Δ : ℕ) (x y : Index) : ℂ :=
  if |num Δ x.1 y.1| ≤ (↑(2^d.y:ℕ):ℤ)
  then MinorKernel.κ d.b (2^d.y) (num Δ x.1 y.1-x.2+y.2) else 0

noncomputable def minor (d : Data) := Finset.univ \ MinorKernel.U d.b (2^d.y)

noncomputable def mode (d : Data) (Δ : ℕ) (ξ : ZMod (ArcTask.modulus d.b)) (x y : Index) :=
  conj (phase ξ x.2) * wave Δ (2^d.y) ξ x.1 y.1 * phase ξ y.2

theorem entry (d : Data) (Δ : ℕ) (x y : Index) :
    raw d Δ x y = (∑ ξ ∈ minor d, mode d Δ ξ x y)/(ArcTask.modulus d.b:ℂ) := by
  by_cases h : |num Δ x.1 y.1| ≤ (↑(2^d.y:ℕ):ℤ)
  · rw [raw,if_pos h,MinorKernel.κ,ArcOrtho.kernel]
    refine congrArg (· /(ArcTask.modulus d.b:ℂ)) (Finset.sum_congr rfl fun ξ _ => ?_)
    unfold mode wave
    rw [if_pos h]
    unfold phase
    rw [← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    apply congrArg ZMod.stdAddChar
    push_cast
    ring
  · simp only [mode,raw,wave,if_neg h,mul_zero,zero_mul,Finset.sum_const_zero,zero_div]

noncomputable def one (d : Data) (Δ : ℕ) (E : Finset Vec) (T : Finset ℕ)
    (u v : Index → ℂ) (ξ : ZMod (ArcTask.modulus d.b)) :=
  ∑ x ∈ E, ∑ y ∈ E, conj (ft T (fun c => u (x,c)) ξ) *
    wave Δ (2^d.y) ξ x y * ft T (fun a => v (y,a)) ξ

private theorem expand (d : Data) (Δ : ℕ) (E : Finset Vec) (T : Finset ℕ)
    (u v : Index → ℂ) (ξ : ZMod (ArcTask.modulus d.b)) :
    one d Δ E T u v ξ =
      ∑ x ∈ E ×ˢ T, ∑ y ∈ E ×ˢ T, conj (u x) * mode d Δ ξ x y * v y := by
  simp only [one,Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [ft,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mode]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

theorem identity (d : Data) (Δ : ℕ) (E : Finset Vec) (T : Finset ℕ)
    (u v : Index → ℂ) :
    (∑ x ∈ E ×ˢ T, ∑ y ∈ E ×ˢ T, conj (u x) * raw d Δ x y * v y) =
      (∑ ξ ∈ minor d, one d Δ E T u v ξ)/(ArcTask.modulus d.b:ℂ) := by
  simp_rw [expand]
  conv_rhs => rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [entry,← mul_div_assoc,div_mul_eq_mul_div,Finset.mul_sum,Finset.sum_mul]

end BPSW.GramTagLift

#check @BPSW.GramTagLift.entry
#check @BPSW.GramTagLift.identity
#print axioms BPSW.GramTagLift.entry
#print axioms BPSW.GramTagLift.identity
