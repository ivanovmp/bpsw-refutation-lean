import Mathlib.Algebra.BigOperators.Fin

set_option Elab.async false
open scoped BigOperators

namespace BPSW.CutoffPad

/-- Fill unused coordinates with `none` so they contribute one to every product. -/
theorem pad {H F : Finset ℕ} {D : ℕ} (h : F ⊆ H) (hd : F.card ≤ D) :
    ∃ t : Fin D → Option (↥H), ∀ f : ℕ → ℕ,
      (∏ i, (t i).elim 1 (fun r => f r.val)) = ∏ r ∈ F, f r := by
  induction D generalizing F with
  | zero =>
    have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨fun _ => none, fun f => by simp [hF]⟩
  | succ D ih =>
    rcases F.eq_empty_or_nonempty with hF | ⟨r, hr⟩
    · exact ⟨fun _ => none, fun f => by simp [hF]⟩
    have hsub : F.erase r ⊆ H := (Finset.erase_subset _ _).trans h
    have hcard : (F.erase r).card ≤ D := by
      rw [Finset.card_erase_of_mem hr]
      omega
    obtain ⟨t, ht⟩ := ih hsub hcard
    refine ⟨Fin.cons (some ⟨r, h hr⟩) t, fun f => ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Option.elim_some, ht f]
    exact Finset.mul_prod_erase F f hr

end BPSW.CutoffPad

#check @BPSW.CutoffPad.pad
#print axioms BPSW.CutoffPad.pad
