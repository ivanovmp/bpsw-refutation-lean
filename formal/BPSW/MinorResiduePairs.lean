import BPSW.MinorResidues
import BPSW.MinorLocalLine

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators Classical

namespace BPSW.MinorResiduePairs

theorem card (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime)
    (α β : (p : ℕ) → ZMod p) (h : ∀ p ∈ T, α p ≠ 0 ∨ β p ≠ 0) :
    ((Finset.univ : Finset (Fin (∏ p ∈ T, p) × Fin (∏ p ∈ T, p))).filter
      (fun z => ∀ p ∈ T, (z.1.val : ZMod p)*α p+(z.2.val : ZMod p)*β p ≠ 0)).card =
      ∏ p ∈ T, p*(p-1) := by
  letI : ∀ p : ↥T, NeZero p.val := fun p => ⟨(ht p.val p.property).ne_zero⟩
  let M := ∏ p ∈ T, p
  let crt := MinorResidues.e T ht
  let f : Fin M × Fin M ≃ ((p : ↥T) → ZMod p.val × ZMod p.val) :=
    { toFun := fun z p => (crt z.1 p, crt z.2 p)
      invFun := fun X => (crt.symm (fun p => (X p).1), crt.symm (fun p => (X p).2))
      left_inv := fun z => Prod.ext (crt.symm_apply_apply z.1) (crt.symm_apply_apply z.2)
      right_inv := by
        intro X
        funext p
        exact Prod.ext (congrFun (crt.apply_symm_apply (fun q => (X q).1)) p)
          (congrFun (crt.apply_symm_apply (fun q => (X q).2)) p) }
  let choices (p : ↥T) : Finset (ZMod p.val × ZMod p.val) :=
    Finset.univ.filter (fun w => w.1*α p.val+w.2*β p.val ≠ 0)
  calc
    _ = (Fintype.piFinset choices).card := by
      apply Finset.card_equiv f
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, choices]
      constructor
      · intro hz p
        change crt z.1 p * α p.val + crt z.2 p * β p.val ≠ 0
        simpa only [crt, MinorResidues.e_apply] using hz p.val p.property
      · intro hz p hp
        have hh := hz ⟨p,hp⟩
        change crt z.1 ⟨p,hp⟩ * α p + crt z.2 ⟨p,hp⟩ * β p ≠ 0 at hh
        simpa only [crt, MinorResidues.e_apply] using hh
    _ = ∏ p : ↥T, (choices p).card := Fintype.card_piFinset _
    _ = ∏ p : ↥T, p.val*(p.val-1) := Finset.prod_congr rfl fun p _ =>
      MinorLocalLine.card (ht p.val p.property) (α p.val) (β p.val) (h p.val p.property)
    _ = _ := Finset.prod_coe_sort T (fun p => p*(p-1))

end BPSW.MinorResiduePairs

#check @BPSW.MinorResiduePairs.card
#print axioms BPSW.MinorResiduePairs.card
