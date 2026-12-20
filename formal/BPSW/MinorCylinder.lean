import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators Classical

namespace BPSW.MinorCylinder

theorem fraction (S T : Finset ℕ) (h : T ⊆ S) (ω₀ : (p : ↥S) → Fin (p.val+1)) :
    (((Finset.univ : Finset ((p : ↥S) → Fin (p.val+1))).filter
        (fun ω => ∀ p : ↥S, p.val ∈ T → ω p = ω₀ p)).card : ℝ) /
      ((Finset.univ : Finset ((p : ↥S) → Fin (p.val+1))).card : ℝ) =
        ∏ p ∈ T, 1/((p:ℝ)+1) := by
  let choices (p : ↥S) : Finset (Fin (p.val+1)) :=
    if p.val ∈ T then {ω₀ p} else Finset.univ
  have hfilter :
      ((Finset.univ : Finset ((p : ↥S) → Fin (p.val+1))).filter
        (fun ω => ∀ p : ↥S, p.val ∈ T → ω p = ω₀ p)) =
        Fintype.piFinset choices := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, choices]
    constructor
    · intro hall p
      by_cases hp : p.val ∈ T
      · simpa only [if_pos hp, Finset.mem_singleton] using hall p hp
      · simp only [if_neg hp, Finset.mem_univ]
    · intro hω p hp
      simpa only [if_pos hp, Finset.mem_singleton] using hω p
  have hratio (p : ↥S) :
      ((choices p).card : ℝ) / (Fintype.card (Fin (p.val+1)) : ℝ) =
        if p.val ∈ T then 1/((p.val:ℝ)+1) else 1 := by
    by_cases hp : p.val ∈ T
    · simp only [choices, if_pos hp, Finset.card_singleton, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    · simp only [choices, if_neg hp, Finset.card_univ, Fintype.card_fin]
      exact div_self (by positivity)
  have hST : S.filter (fun p => p ∈ T) = T := by
    ext p
    exact ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => Finset.mem_filter.mpr ⟨h hp, hp⟩⟩
  rw [hfilter, Fintype.card_piFinset, Finset.card_univ, Fintype.card_pi,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  calc
    _ = ∏ p : ↥S, if p.val ∈ T then 1/((p.val:ℝ)+1) else 1 :=
      Finset.prod_congr rfl fun p _ => hratio p
    _ = ∏ p ∈ S, if p ∈ T then 1/((p:ℝ)+1) else 1 :=
      Finset.prod_coe_sort S (fun p => if p ∈ T then 1/((p:ℝ)+1) else 1)
    _ = _ := by rw [← Finset.prod_filter, hST]

end BPSW.MinorCylinder

#check @BPSW.MinorCylinder.fraction
#print axioms BPSW.MinorCylinder.fraction
