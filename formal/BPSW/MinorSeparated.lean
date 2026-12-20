import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

set_option Elab.async false

open scoped Classical

namespace BPSW.MinorSeparated

private theorem interval_count (T : Finset ℝ) (p B : ℝ) (hp : 0 < p) :
    ∀ A : ℝ, A ≤ B →
      (∀ x ∈ T, A ≤ x ∧ x ≤ B) →
      (∀ x ∈ T, ∀ y ∈ T, x < y → p ≤ 4*(y-x)) →
      (T.card:ℝ)*p ≤ 4*(B-A)+p := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro A hAB _ _
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith only [hAB, hp]
  | insert i T hmin ih =>
    intro A hAB hbox hsep
    have hi : i ∈ insert i T := Finset.mem_insert_self _ _
    have hni : i ∉ T := fun h => (lt_irrefl i) (hmin i h)
    rw [Finset.card_insert_of_notMem hni, Nat.cast_add, Nat.cast_one]
    by_cases hT : T.Nonempty
    · have hnext (x : ℝ) (hx : x ∈ T) : i+p/4 ≤ x ∧ x ≤ B := by
        have hx' : x ∈ insert i T := Finset.mem_insert.mpr (Or.inr hx)
        have hgap := hsep i hi x hx' (hmin x hx)
        exact ⟨by linarith only [hgap], (hbox x hx').2⟩
      obtain ⟨x, hx⟩ := hT
      have hiB : i+p/4 ≤ B := (hnext x hx).1.trans (hnext x hx).2
      have htail := ih (i+p/4) hiB hnext
        (fun x hx y hy hxy => hsep x (Finset.mem_insert.mpr (Or.inr hx))
          y (Finset.mem_insert.mpr (Or.inr hy)) hxy)
      linarith only [htail, (hbox i hi).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty, Nat.cast_zero, zero_add, one_mul]
      linarith only [hAB]

/-- A separated finite set in the interval [-Y,Y] has at most one point
more than the length divided by the minimum gap. -/
theorem bound {α : Type*} (S : Finset α) (f : α → ℝ) (Y p : ℝ)
    (hY : 0 ≤ Y) (hp : 0 < p) (hbox : ∀ x ∈ S, |f x| ≤ Y)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → p ≤ 4*|f x-f y|) :
    (S.card:ℝ) ≤ 8*Y/p+1 := by
  have hinj : Set.InjOn f (S : Set α) := by
    intro x hx y hy hxy
    by_contra hn
    have hh := hsep x hx y hy hn
    rw [hxy, sub_self, abs_zero, mul_zero] at hh
    exact hp.not_ge hh
  have hbox' (x : ℝ) (hx : x ∈ S.image f) : -Y ≤ x ∧ x ≤ Y := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact abs_le.mp (hbox u hu)
  have hsep' (x : ℝ) (hx : x ∈ S.image f) (y : ℝ) (hy : y ∈ S.image f) (hxy : x < y) :
      p ≤ 4*(y-x) := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hh := hsep u hu v hv (fun hn => hxy.ne (congrArg f hn))
    rw [abs_of_nonpos (sub_nonpos.mpr hxy.le), neg_sub] at hh
    exact hh
  have hc := interval_count (S.image f) p Y hp (-Y) (by linarith only [hY]) hbox' hsep'
  rw [Finset.card_image_of_injOn hinj] at hc
  rw [show 8*Y/p+1 = (8*Y+p)/p by rw [add_div, div_self hp.ne']]
  exact (le_div_iff₀ hp).mpr (by linarith only [hc])

end BPSW.MinorSeparated

#check @BPSW.MinorSeparated.bound
#print axioms BPSW.MinorSeparated.bound
