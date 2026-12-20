import BPSW.SieveEscape

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignedClass


open DirichletCharacter

theorem bound {q : ℕ} [NeZero q] (S : Finset ℕ) (w : ℕ → ℂ) (x : ZMod q)
    (hu : ∀ n ∈ S, w n ≠ 0 → n.Coprime q) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ f : ℕ, ∀ [NeZero f], f ∣ q → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ n ∈ S, w n * χ n‖ ≤ R) :
    ‖∑ n ∈ S with (↑(n:ℕ):ZMod q) = x, w n‖ ≤ R := by
  by_cases hx : IsUnit x
  · have hb (χ : DirichletCharacter ℂ q) : ‖∑ n ∈ S, w n * χ n‖ ≤ R := by
      have hd := χ.conductor_dvd_level
      haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
      refine le_trans (le_of_eq ?_) (h χ.conductor hd _ χ.primitiveCharacter_isPrimitive)
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hw : w n = 0
      · simp [hw]
      have he := χ.primitiveCharacter_apply_of_isCoprime
        (Nat.isCoprime_iff_coprime.mpr (hu n hn hw))
      simp only [Int.cast_natCast] at he
      rw [he]
    have he : (q.totient:ℂ) * (∑ n ∈ S with (↑(n:ℕ):ZMod q) = x, w n) =
        ∑ χ : DirichletCharacter ℂ q, χ x⁻¹ * ∑ n ∈ S, w n * χ n := by
      simp only [Finset.sum_filter,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      have he' := sum_char_inv_mul_char_eq ℂ hx (↑(n:ℕ):ZMod q)
      calc
        _ = w n * (∑ χ : DirichletCharacter ℂ q, χ x⁻¹ * χ n) := by
          simp only [he',show (x = (n:ZMod q)) ↔ (↑n = x) from eq_comm]
          split <;> ring
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun χ _ => by ring
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)) :
      (0:ℝ) < q.totient)
    rw [← Complex.norm_natCast (q.totient),← norm_mul,he]
    refine (norm_sum_le _ _).trans ?_
    have ht (χ : DirichletCharacter ℂ q) :
        ‖χ x⁻¹ * ∑ n ∈ S, w n * χ n‖ ≤ R := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hb χ)
    refine (Finset.sum_le_sum fun χ _ => ht χ).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card,
      card_eq_totient_of_hasEnoughRootsOfUnity,Complex.norm_natCast]
  · have hz (n : ℕ) (hn : n ∈ S.filter (fun n => (↑(n:ℕ):ZMod q) = x)) : w n = 0 := by
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hn
      by_contra ht
      exact hx (he ▸ (ZMod.isUnit_iff_coprime n q).mpr (hu n hs ht))
    rw [Finset.sum_eq_zero hz,norm_zero]
    exact hR

end BPSW.SignedClass

#check @BPSW.SignedClass.bound
#print axioms BPSW.SignedClass.bound
