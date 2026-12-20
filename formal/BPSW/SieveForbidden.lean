import BPSW.SieveActual

set_option Elab.async false
set_option maxHeartbeats 670000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveProject BPSW.SieveMask
open BPSW.SieveLoss BPSW.SieveScreen BPSW.SieveActual BPSW.SieveKernel BPSW.SieveTarget

namespace BPSW.SieveForbidden

variable {P d b A r : ℕ} [NeZero P] [NeZero d] {T Q : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ}

theorem bound (C : Finset (U P)) {j k : ℕ} (hj : r*j ≤ k)
    (hr : 0 < r) (hj' : 0 < j) : scale C d k ≤ scale C d j * (1/(r:ℝ)) := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  unfold scale
  rw [div_mul_div_comm,mul_one,mul_assoc (Nat.totient P : ℝ),
    mul_assoc (Nat.totient (d^2):ℝ),mul_comm (j:ℝ) (r:ℝ)]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)) (by positivity)

theorem project (hQ : Primes Q) (hr : r ∈ Q)
    (hp : P.Coprime (d^2 * (modulus Q*r)))
    (hd : (d^2).Coprime (modulus Q*r)) (hz : Cancel C except)
    (ht : ∀ a ∈ T, w a ≠ 0 → 1 < a ∧ a.Coprime (P*(d^2*(modulus Q*r))))
    (hb : b.Coprime d) (H : Subgroup (U (modulus Q))) (x : U (modulus Q)) (A : ℕ) :
    liftPrice T (weight (masked C w) b d A H x) r = 0 ∨
    ∃ α, α ≤ scale C d H.index * (1/(r:ℝ)) ∧
      Projects T w (P*d^2*modulus Q*r) C.card except α
        (liftPrice T (weight (masked C w) b d A H x) r) := by
  have hs := MasterLaw.squarefree hQ
  letI : NeZero (modulus Q) := ⟨hs.ne_zero⟩
  letI : NeZero r := ⟨(hQ r hr).ne_zero⟩
  have hdiv : r ∣ modulus Q := Finset.dvd_prod_of_mem _ hr
  rcases lifted (hQ r hr) hdiv H x A with hu | hu
  · left
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases hw : w a = 0
    · simp [weight,masked,hw]
    obtain ⟨hl,ha'⟩ := ht a ha hw
    have hc : a.Coprime (modulus Q*r) :=
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp ha').2).2
    by_cases h : r^2 ∣ a+1
    · have hn := fun hm => hu a hl hc ⟨hm,h⟩
      rw [if_pos h,weight,if_neg (fun he => hn he.2)]
    · simp [h]
  · right
    have hi := index_le (hQ r hr) hdiv hs H
    have hj : 0 < H.index := by rw [← SieveTarget.card H]; exact Fintype.card_pos
    have hk := (mul_pos (hQ r hr).pos hj).trans_le hi
    refine ⟨_,bound C hi (hQ r hr).pos hj,?_⟩
    rw [mul_assoc (P*d^2),mul_assoc P]
    refine SieveRealize.project hp hz ht (product hd (paid b (hb.pow_right 2)) hu)
      ?_ (fun a => if r^2 ∣ a+1 then weight (masked C w) b d A H x a else 0) ?_
    · rw [Nat.cast_mul]
      exact scale_eq C d _ hk
    · intro a _
      by_cases h : r^2 ∣ a+1 <;> simp [h,weight]

end BPSW.SieveForbidden

#check @BPSW.SieveForbidden.bound
#check @BPSW.SieveForbidden.project
#print axioms BPSW.SieveForbidden.bound
#print axioms BPSW.SieveForbidden.project
