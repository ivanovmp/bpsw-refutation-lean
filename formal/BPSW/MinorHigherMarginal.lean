import BPSW.MinorIncomingWeight

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorHigherMarginal

open TagChoice (Tags)
open MinorArray (Arr)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

def matchAbove (i : ↥I) (g : Tags I P) (X : Arr I P 1) : Prop :=
  ∀ j : ↥I, i < j → g j = X 0 j

theorem marginal {J b : ℕ} (hf : BandFamily.Family J b I P) (i : ↥I) (g : Tags I P) :
    (∏ j ∈ (Finset.univ : Finset ↥I).filter (fun j => i < j),
      (1/((g j).val:ℝ))/MarkHarmonic.mass (P j.val)) =
    ∑ X : Arr I P 1, if matchAbove i g X then MinorProb.prob X else 0 := by
  let w (j : ↥I) (p : ↥(P j.val)) : ℝ :=
    (1/(p.val:ℝ))/MarkHarmonic.mass (P j.val)
  let S (j : ↥I) : Finset ↥(P j.val) := if i < j then {g j} else Finset.univ
  have hw (j : ↥I) : (∑ p : ↥(P j.val), w j p) = 1 := by
    have hm := (hf.size j.val j.property).1
    dsimp only [w]
    rw [← Finset.sum_div, Finset.sum_coe_sort (P j.val) (fun p : ℕ => 1/(p:ℝ))]
    exact div_self (ne_of_gt (zero_lt_one.trans_le hm))
  have hS (f : Tags I P) :
      f ∈ Fintype.piFinset S ↔ matchAbove i g (fun _ => f) := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h j hj
      exact (by simpa only [S, if_pos hj, Finset.mem_singleton] using h j : f j = g j).symm
    · intro h j
      by_cases hj : i < j
      · simp only [S, if_pos hj, Finset.mem_singleton]
        exact (h j hj).symm
      · simp only [S, if_neg hj, Finset.mem_univ]
  change (∏ j ∈ Finset.univ.filter (fun j : ↥I => i < j), w j (g j)) = _
  calc
    _ = ∏ j : ↥I, (∑ p ∈ S j, w j p) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : i < j
      · simp only [S, if_pos hj, Finset.sum_singleton]
      · simp only [S, if_neg hj, hw]
    _ = ∑ f ∈ Fintype.piFinset S, ∏ j, w j (f j) := Finset.prod_univ_sum _ _
    _ = ∑ f ∈ Fintype.piFinset S, MinorProb.prob (m:=1) (fun _ => f) := by
      apply Finset.sum_congr rfl
      intro f _
      exact MinorIncomingWeight.prob_one_product f
    _ = ∑ X : Arr I P 1, if matchAbove i g X then MinorProb.prob X else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun f _ => (fun _ => f : Arr I P 1)) ?_ ?_ ?_ ?_
      · intro f h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS f).mp h⟩
      · intro f _ f' _ he
        exact congrFun he 0
      · intro X hX
        have he : (fun _ => X 0 : Arr I P 1) = X := by
          funext j
          have hj : j = 0 := Subsingleton.elim _ _
          rw [hj]
        refine ⟨X 0, (hS _).mpr ?_, he⟩
        rw [he]
        exact (Finset.mem_filter.mp hX).2
      · intro f _
        rfl

end BPSW.MinorHigherMarginal

#check @BPSW.MinorHigherMarginal.matchAbove
#check @BPSW.MinorHigherMarginal.marginal
#print axioms BPSW.MinorHigherMarginal.matchAbove
#print axioms BPSW.MinorHigherMarginal.marginal
