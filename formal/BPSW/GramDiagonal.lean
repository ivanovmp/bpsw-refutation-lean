import BPSW.GramCauchy

set_option Elab.async false

open scoped BigOperators Classical ComplexConjugate

namespace BPSW.GramDiagonal

def Bound {α : Type} (E : Finset α) (A : α → α → ℂ) (R : ℝ) : Prop :=
  ∀ u v : α → ℂ, ‖∑ x ∈ E, ∑ y ∈ E, conj (u x)*A x y*v y‖^2 ≤
    R*(∑ x ∈ E, ‖u x‖^2)*(∑ y ∈ E, ‖v y‖^2)

variable {α : Type} {E : Finset α} {A : α → α → ℂ} {R : ℝ}

private noncomputable def form (E : Finset α) (A : α → α → ℂ) (u v : α → ℂ) : ℂ :=
  ∑ x ∈ E, ∑ y ∈ E, conj (u x)*A x y*v y

private noncomputable def gate (r : α → ℕ) (p : ℕ) (u : α → ℂ) (x : α) : ℂ :=
  if r x = p then u x else 0

private theorem gate_energy (E : Finset α) (r : α → ℕ) (u : α → ℂ) :
    (∑ p ∈ E.image r, ∑ x ∈ E, ‖gate r p u x‖^2) = ∑ x ∈ E, ‖u x‖^2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single_of_mem (r x) (Finset.mem_image_of_mem r hx)]
  · simp [gate]
  · intro p _ hp
    simp [gate, hp.symm]

private theorem block_eq (E : Finset α) (A : α → α → ℂ) (r : α → ℕ) (u v : α → ℂ) :
    form E (fun x y => if r x = r y then A x y else 0) u v =
      ∑ p ∈ E.image r, form E A (gate r p u) (gate r p v) := by
  unfold form
  rw [Finset.sum_comm (s:=E.image r) (t:=E)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm (s:=E.image r) (t:=E)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single_of_mem (r x) (Finset.mem_image_of_mem r hx)]
  · by_cases he : r x = r y
    · simp [gate, he]
    · have hn : r y ≠ r x := fun hh => he hh.symm
      simp [gate, he, hn]
  · intro p _ hp
    simp only [gate, if_neg hp.symm, map_zero, zero_mul]

private theorem keep_one (hR : 0 ≤ R) (h : Bound E A R) (r : α → ℕ) :
    Bound E (fun x y => if r x = r y then A x y else 0) R := by
  intro u v
  change ‖form E (fun x y => if r x = r y then A x y else 0) u v‖^2 ≤ _
  rw [block_eq]
  have hh := GramCauchy.sum (E.image r) (fun p => form E A (gate r p u) (gate r p v))
    (fun p => ∑ x ∈ E, ‖gate r p u x‖^2) (fun p => ∑ x ∈ E, ‖gate r p v x‖^2)
    hR (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun p _ => h (gate r p u) (gate r p v))
  rw [gate_energy, gate_energy] at hh
  exact hh

private theorem remove_one (hR : 0 ≤ R) (h : Bound E A R) (r : α → ℕ) :
    Bound E (fun x y => if r x ≠ r y then A x y else 0) (4*R) := by
  intro u v
  let D (x y : α) := if r x = r y then A x y else 0
  change ‖form E (fun x y => if r x ≠ r y then A x y else 0) u v‖^2 ≤ _
  have hd : form E (fun x y => if r x ≠ r y then A x y else 0) u v =
      form E A u v - form E D u v := by
    unfold form
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases he : r x = r y <;> simp [D, he]
  rw [hd]
  have hA := h u v
  have hD := keep_one hR h r u v
  change ‖form E A u v‖^2 ≤ _ at hA
  change ‖form E D u v‖^2 ≤ _ at hD
  calc
    _ ≤ (‖form E A u v‖ + ‖form E D u v‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ ≤ _ := by nlinarith only [hA, hD, sq_nonneg (‖form E A u v‖-‖form E D u v‖)]

/-- Subtract all equal-label blocks one band at a time. -/
theorem remove {ι : Type} (hR : 0 ≤ R) (h : Bound E A R) (I : Finset ι) (r : ι → α → ℕ) :
    Bound E (fun x y => if ∀ i ∈ I, r i x ≠ r i y then A x y else 0) (4^I.card*R) := by
  induction I using Finset.induction_on with
  | empty => simpa using h
  | insert i I hi ih =>
      have hstep := remove_one (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) _) hR) ih (r i)
      have heq : (fun x y => if r i x ≠ r i y then
          (if ∀ j ∈ I, r j x ≠ r j y then A x y else 0) else 0) =
          (fun x y => if ∀ j ∈ insert i I, r j x ≠ r j y then A x y else 0) := by
        funext x y
        simp only [Finset.forall_mem_insert]
        by_cases he : r i x = r i y <;> simp [he]
      rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      rwa [heq] at hstep

end BPSW.GramDiagonal

#check @BPSW.GramDiagonal.Bound
#print axioms BPSW.GramDiagonal.Bound
#check @BPSW.GramDiagonal.remove
#print axioms BPSW.GramDiagonal.remove
