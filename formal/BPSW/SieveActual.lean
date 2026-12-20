import BPSW.SieveRealize
import BPSW.SieveTarget
import BPSW.SieveSigns

set_option Elab.async false
set_option maxHeartbeats 670000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveProject BPSW.SieveMask
open BPSW.SieveSigns BPSW.SieveLoss BPSW.SieveSubtract BPSW.ShortCount BPSW.SieveScreen

namespace BPSW.SieveActual

variable {P d b A : ℕ} [NeZero P] [NeZero d] {T Q W : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ}

noncomputable def scale (C : Finset (U P)) (d j : ℕ) : ℝ :=
  C.card / ((Nat.totient P : ℝ) * (Nat.totient (d^2) * (j:ℝ)))

theorem scale_eq (C : Finset (U P)) (d j : ℕ) [NeZero d] (hj : 0 < j) :
    (Nat.totient P : ℝ) * (Nat.totient (d^2) * (j:ℝ)) * scale C d j = C.card := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  exact mul_div_cancel₀ _ (by positivity)

theorem main (hQ : Primes Q) (hW : Primes W) (h2 : ∀ p ∈ W, 2 < p)
    (hp : P.Coprime (d^2 * modulus Q * modulus W))
    (hd : (d^2).Coprime (modulus Q)) (hc : (d^2 * modulus Q).Coprime (modulus W))
    (hz : Cancel C except)
    (ht : ∀ a ∈ T, w a ≠ 0 → 1 < a ∧ a.Coprime (P*(d^2*modulus Q*modulus W)))
    (hb : b.Coprime d) (H : Subgroup (U (modulus Q))) (x : U (modulus Q)) (A : ℕ) :
    Projects T w (P*d^2*modulus Q*modulus W) C.card except
      (scale C d H.index * g W) (price T (weight (masked C w) b d A H x) hits W) := by
  letI : NeZero (modulus Q) := ⟨(MasterLaw.squarefree hQ).ne_zero⟩
  letI : NeZero (modulus W) := ⟨(MasterLaw.squarefree hW).ne_zero⟩
  have hh : Class (modulus W) (signs (modulus W)).index (fun a => W ⊆ hits a) := by
    let J := signs (modulus W)
    refine ⟨U (modulus W) ⧸ J,inferInstance,inferInstance,QuotientGroup.mk' J,
      1,QuotientGroup.mk'_surjective J,SieveTarget.card J,?_⟩
    exact fun _ ha u hu => quotient_eq_one_iff hW ha u hu
  have hj : 0 < H.index := by
    rw [← SieveTarget.card H]
    exact Fintype.card_pos
  have hf := product hc (product hd (paid b (hb.pow_right 2)) (SieveTarget.high H x A)) hh
  rw [mul_assoc P (d^2),mul_assoc P]
  refine SieveRealize.project hp hz ht hf ?_
    (fun a => if W ⊆ hits a then weight (masked C w) b d A H x a else 0) ?_
  · push_cast
    rw [← scale_eq C d H.index hj,← mul_one ((Nat.totient P:ℝ) * _ * scale C d H.index),
      ← index_mul_g hW h2]
    ring
  · intro a _
    unfold weight
    by_cases h : W ⊆ hits a <;> simp [h]

end BPSW.SieveActual

#check @BPSW.SieveActual.scale_eq
#check @BPSW.SieveActual.main
#print axioms BPSW.SieveActual.scale_eq
#print axioms BPSW.SieveActual.main
