import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factors

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators

namespace BPSW.SignalMultiplicity

theorem bound {ι : Type*} [Fintype ι] {E : Finset (ι → ℕ)} {n : ℕ}
    (h : ∀ f ∈ E, (∀ i, (f i).Prime) ∧ (∏ i, f i) = n) :
    E.card ≤ (Fintype.card ι).factorial := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  let e := (Fintype.equivFin ι).symm
  let labels (f : ι → ℕ) := List.ofFn (fun j => f (e j))
  have hperm (f : ι → ℕ) (hf : f ∈ E) : (labels f).Perm n.primeFactorsList := by
    refine Nat.primeFactorsList_unique ?_ ?_
    · calc
        (labels f).prod = ∏ j, f (e j) := List.prod_ofFn
        _ = ∏ i, f i := e.prod_comp f
        _ = n := (h f hf).2
    · intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact (h f hf).1 (e j)
  have hinj : Function.Injective labels := by
    intro f g he
    have hg : (fun j => f (e j)) = fun j => g (e j) :=
      List.ofFn_injective he
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun hg j
  calc
    _ ≤ (labels f₀).permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn labels _ hinj.injOn
      intro f hf
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr ((hperm f hf).trans (hperm f₀ hf₀).symm))
    _ ≤ (labels f₀).permutations.length := List.toFinset_card_le _
    _ = _ := by simp only [List.length_permutations, labels, List.length_ofFn]

end BPSW.SignalMultiplicity

#check @BPSW.SignalMultiplicity.bound
#print axioms BPSW.SignalMultiplicity.bound