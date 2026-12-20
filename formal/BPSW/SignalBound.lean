import BPSW.ArcCauchy
import BPSW.ArcTwoCosts
import BPSW.ArcGrid

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalBound


variable {α : Type} {K : Finset ℤ}

theorem weighted (K : Finset ℤ) (c f : ℤ → ℂ) {A C : ℝ}
    (hc : ∀ k ∈ K, ‖c k‖ ≤ A) (hf : ∑ k ∈ K, ‖f k‖^2 ≤ C) :
    (∑ k ∈ K, ‖c k * f k‖^2) ≤ A^2 * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc k hk) _) (sq_nonneg _)

noncomputable def rare (b : ℕ) (K : Finset ℤ) (C : ℤ → ℂ) :=
  K.filter fun k => 1/(b:ℝ)^352 < ‖C k‖

theorem combine {b q P : ℕ} [NeZero q] (hb : 32 ≤ b) (hq : q ≤ b^64)
    (C F L : ZMod q → ℤ → ℂ) (R : ZMod q → ZMod q → ℤ → ℂ)
    (hc : ∀ z, ∀ k ∈ K, ‖C z k‖ ≤ 1)
    (hf : ∀ z, (∑ k ∈ K, ‖F z k‖^2) ≤ (P:ℝ)*6000*(b:ℝ)^300)
    (he : ∀ z k, F z k = ∑ x, L x k * R z x k)
    (hl : ∀ z x, ∀ k ∈ rare b K (C z), ‖L x k‖ ≤ 1/(b:ℝ)^240)
    (hr : ∀ z x, (∑ k ∈ rare b K (C z), ‖R z x k‖^2) ≤ (P:ℝ)*(b:ℝ)^6) :
    (∑ k ∈ K, ‖∑ z, C z k * F z k‖^2) ≤ (P:ℝ)/(560*(b:ℝ)^202) := by
  refine le_trans ?_ (ArcTwoCosts.bound (P := P) hb hq)
  have hcq : (q:ℝ)^2 = ((Finset.univ : Finset (ZMod q)).card:ℝ)^2 := by simp [ZMod.card]
  rw [hcq]
  refine ArcCauchy.bound Finset.univ K (fun z k => C z k * F z k) ?_
  intro z _
  let E := rare b K (C z)
  have hsub : E ⊆ K := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hsub]
  refine add_le_add (weighted _ _ _ ?_ ?_) ?_
  · intro k hk
    obtain ⟨hk', hn⟩ := Finset.mem_sdiff.mp hk
    exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hk',h⟩)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => sq_nonneg _)).trans (hf z)
  · have hb' := ArcCauchy.bound Finset.univ E (fun x k => L x k * R z x k)
      (fun x _ => weighted E _ _ (hl z x) (hr z x))
    simp only [← he] at hb'
    have hw := weighted E (C z) (F z) (fun k hk => hc z k (hsub hk)) hb'
    simpa only [one_pow,one_mul] using hw

end BPSW.SignalBound

#check @BPSW.SignalBound.weighted
#check @BPSW.SignalBound.combine
#print axioms BPSW.SignalBound.weighted
#print axioms BPSW.SignalBound.combine
