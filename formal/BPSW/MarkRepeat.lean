import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators Classical

namespace BPSW.MarkRepeat

def Good {k Z : ℕ} (B : ℕ) (u : Fin k → Fin Z) : Prop :=
  ∀ i j, i ≠ j → (u i).val % B ≠ (u j).val % B

private def collision {k Z : ℕ} (B : ℕ) (i j : Fin k) : Finset (Fin k → Fin Z) :=
  Finset.univ.filter fun u => (u i).val % B = (u j).val % B

private def refill {B Z : ℕ} (hB : 0 < B) (hZ : B ∣ Z) (x : Fin Z) (t : Fin B) : Fin Z :=
  ⟨B*(x.val/B)+t.val, by
    have hx : x.val/B < Z/B := (Nat.div_lt_iff_lt_mul hB).2
      (by simpa only [Nat.div_mul_cancel hZ] using x.isLt)
    calc
      _ < B*(x.val/B)+B := Nat.add_lt_add_left t.isLt _
      _ = B*(x.val/B+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ B*(Z/B) := Nat.mul_le_mul_left _ hx
      _ = Z := Nat.mul_div_cancel' hZ⟩

private theorem refill_mod {B Z : ℕ} (hB : 0 < B) (hZ : B ∣ Z) (x : Fin Z) (t : Fin B) :
    (refill hB hZ x t).val % B = t.val := by
  change (B*(x.val/B)+t.val) % B = t.val
  rw [Nat.add_comm (B*(x.val/B)), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]

private theorem refill_div {B Z : ℕ} (hB : 0 < B) (hZ : B ∣ Z) (x : Fin Z) (t : Fin B) :
    (refill hB hZ x t).val / B = x.val/B := by
  change (B*(x.val/B)+t.val) / B = x.val/B
  rw [Nat.mul_add_div hB, Nat.div_eq_of_lt t.isLt, Nat.add_zero]

private theorem collision_bound {k Z B : ℕ} (hB : 0 < B) (hZ : B ∣ Z) {i j : Fin k}
    (hij : i ≠ j) : B*(collision (Z := Z) B i j).card ≤ Z^k := by
  let F := collision (Z := Z) B i j
  let f (x : ↥F × Fin B) : Fin k → Fin Z :=
    Function.update x.1.val j (refill hB hZ (x.1.val j) x.2)
  have hf : Function.Injective f := by
    intro x y he
    have hnew : refill hB hZ (x.1.val j) x.2 = refill hB hZ (y.1.val j) y.2 := by
      simpa only [f, Function.update_self] using congrFun he j
    have hout (r : Fin k) (hr : r ≠ j) : x.1.val r = y.1.val r := by
      simpa only [f, Function.update_of_ne hr] using congrFun he r
    have hmod : (x.1.val j).val % B = (y.1.val j).val % B :=
      ((Finset.mem_filter.mp x.1.property).2.symm.trans
        (congrArg (fun a : Fin Z => a.val % B) (hout i hij))).trans
        (Finset.mem_filter.mp y.1.property).2
    have hdiv : (x.1.val j).val/B = (y.1.val j).val/B := by
      simpa only [refill_div] using congrArg (fun a : Fin Z => a.val/B) hnew
    have hj : x.1.val j = y.1.val j := by
      apply Fin.ext
      have ex := Nat.mod_add_div (x.1.val j).val B
      have ey := Nat.mod_add_div (y.1.val j).val B
      rw [hmod, hdiv] at ex
      exact ex.symm.trans ey
    apply Prod.ext
    · apply Subtype.ext
      funext r
      by_cases hr : r=j
      · simpa only [hr] using hj
      · exact hout r hr
    · apply Fin.ext
      simpa only [refill_mod] using congrArg (fun a : Fin Z => a.val % B) hnew
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fun, F,
    Nat.mul_comm B] using Fintype.card_le_of_injective f hf

theorem bound {k Z B : ℕ} (hB : 0 < B) (hZ : B ∣ Z) :
    B * (Finset.univ.filter fun u : Fin k → Fin Z => ¬ Good B u).card ≤ k^2 * Z^k := by
  let P := (Finset.univ : Finset (Fin k × Fin k)).filter fun p => p.1 ≠ p.2
  let C (p : Fin k × Fin k) := collision (Z := Z) B p.1 p.2
  let Bad := (Finset.univ : Finset (Fin k → Fin Z)).filter fun u => ¬ Good B u
  have hsub : Bad ⊆ P.biUnion C := by
    intro x hx
    by_contra ht
    apply (Finset.mem_filter.mp hx).2
    intro i j hij he
    exact ht (Finset.mem_biUnion.mpr ⟨(i,j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
  have hP : P.card ≤ k^2 := by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two] using
      Finset.card_le_card (Finset.subset_univ P)
  calc
    _ ≤ B*(P.biUnion C).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ B*(∑ p ∈ P, (C p).card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ p ∈ P, B*(C p).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _p ∈ P, Z^k := Finset.sum_le_sum fun p hp => collision_bound hB hZ (Finset.mem_filter.mp hp).2
    _ = P.card*Z^k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hP

theorem sep {k Z h : ℕ} {u : Fin k → Fin Z} (hu : Good (2^h) u) (c : ℤ)
    (i j : Fin k) (hij : i ≠ j) :
    ¬(2 : ℤ)^h ∣ ((u i).val-c)-((u j).val-c) := by
  intro hd
  apply hu i j hij
  change (u i).val ≡ (u j).val [MOD (2 : ℕ)^h]
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat,
    show (↑(u j).val : ℤ)-(u i).val = -(((u i).val-c)-((u j).val-c)) by ring]
  exact Int.dvd_neg.mpr hd

end BPSW.MarkRepeat

#check @BPSW.MarkRepeat.Good
#check @BPSW.MarkRepeat.bound
#check @BPSW.MarkRepeat.sep
#print axioms BPSW.MarkRepeat.bound
#print axioms BPSW.MarkRepeat.sep
