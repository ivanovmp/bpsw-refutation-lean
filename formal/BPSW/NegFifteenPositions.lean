import BPSW.NegFifteenSupport

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.NegFifteenPositions

open NegFifteenSupport LocalPrescription
variable {ι : Type}

/-- Counting large local orders without logarithms or rounding assumptions. -/
theorem many_positions (I : Finset ι) (f : ι → ℕ) {x d l : ℕ}
    (hx : 0 < x) (hd : 0 < d) (hf : ∀ i ∈ I, f i ≤ x)
    (hbig : d ^ I.card * x ^ (l - 1) < ∏ i ∈ I, f i) :
    l ≤ (I.filter fun i => d ≤ f i).card := by
  by_contra! h
  apply hbig.not_ge
  calc
    _ ≤ ∏ i ∈ I, d * (if d ≤ f i then x else 1) := by
      refine Finset.prod_le_prod' fun i hi => ?_
      split
      · exact (hf i hi).trans (Nat.le_mul_of_pos_left _ hd)
      · rw [mul_one]; omega
    _ = d ^ I.card * x ^ (I.filter fun i => d ≤ f i).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))

/-- Control the sum of absolute errors on an arbitrary fixed prefix. -/
theorem restrict_error (B F : Finset ℕ) (hF : F ⊆ B) (w : ℕ → ℂ) {b e : ℝ}
    (he : 0 ≤ e) (hscale : (F.card : ℝ) * b ≤ e^2)
    (h : (∑ j ∈ B, ‖1 - w j‖^2) ≤ b) :
    (∑ j ∈ F, ‖w j - 1‖) ≤ e := by
  have hsub : (∑ j ∈ F, ‖1 - w j‖^2) ≤ b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => sq_nonneg _)).trans h
  have hs : (∑ j ∈ F, ‖w j - 1‖)^2 ≤ e^2 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg F.card)).trans hscale)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, norm_sub_rev (1 : ℂ)]
      using Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun j => ‖1 - w j‖)
  exact le_of_sq_le_sq hs he

variable [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {d Q R : ℕ}

/-- The fixed prefix survives any allowed deletion. Losing all its
positions still leaves l high orders on the sampled coordinates. -/
theorem prefix_positions (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B F : Finset ℕ) (hF : F ⊆ B) (P : Finset ι)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (r : ℕ → (ZMod R)ˣ)
    {b e : ℝ} {x t l H : ℕ} (he : 0 ≤ e) (hscale : (F.card : ℝ) * b ≤ e^2)
    (hx : 0 < x) (ht : 0 < t)
    (hcard : ∀ i, Nat.card (G i) ≤ x)
    (hH : t ^ Fintype.card ι * x ^ (l + P.card - 1) ≤ H)
    (hs : supported ρ B u v r b H) :
    ∃ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q) (χ : NegFifteenClass.Char R),
      (∑ j ∈ F, ‖ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
        χ (Additive.ofMul (r j)) - 1‖) ≤ e ∧
      l ≤ ((Finset.univ.filter fun i => t ≤ orderOf (localChar ρ i ν)) \ P).card := by
  obtain ⟨ψ, ν, χ, hnear, hbig⟩ := hs
  refine ⟨ψ, ν, χ, restrict_error B F hF (fun j =>
    ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
      χ (Additive.ofMul (r j))) he hscale hnear, ?_⟩
  let f := fun i => orderOf (localChar ρ i ν)
  have hf (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : f i ≤ x := by
    exact (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard (localChar ρ i ν))).trans (by
      rw [Nat.card_eq_fintype_card, AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G i ≃ Additive (G i)).symm,
        ← Nat.card_eq_fintype_card]
      exact hcard i)
  have h := many_positions Finset.univ f (l := l + P.card) hx ht hf
    (by rw [Finset.card_univ]; exact hH.trans_lt hbig)
  exact (Nat.le_sub_of_add_le h).trans (Finset.le_card_sdiff P _)

end BPSW.NegFifteenPositions
#check @BPSW.NegFifteenPositions.many_positions
#print axioms BPSW.NegFifteenPositions.many_positions
#check @BPSW.NegFifteenPositions.restrict_error
#print axioms BPSW.NegFifteenPositions.restrict_error
#check @BPSW.NegFifteenPositions.prefix_positions
#print axioms BPSW.NegFifteenPositions.prefix_positions
