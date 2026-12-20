import BPSW.SieveLayer
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.SieveInterval

variable {α : Type*} {U Y : ℕ} {B L : ℝ}

def Peak (U Y : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ a b c, U < a → a ≤ b → b ≤ c → c ≤ Y → min (g a) (g c) ≤ g b

theorem mean (S : Finset α) (f : α → ℕ → ℂ) (g : ℕ → ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg : ∀ i ∈ Finset.Ioc U Y, 0 ≤ g i ∧ g i ≤ L) (hp : Peak U Y g)
    (h : ∀ a b, U ≤ a → a < b → b ≤ Y →
      (∑ j ∈ S, ‖∑ i ∈ Finset.Ioc a b, f j i‖) ≤ B) :
    (∑ j ∈ S, ‖∑ i ∈ Finset.Ioc U Y, (g i : ℂ) * f j i‖) ≤ L*B := by
  refine SieveLayer.bound S _ f g hB hL hg ?_
  intro t _
  let M := (Finset.Ioc U Y).filter fun i => t ≤ g i
  change (∑ j ∈ S, ‖∑ i ∈ M, f j i‖) ≤ B
  by_cases hm : M.Nonempty
  · let a := M.min' hm
    let b := M.max' hm
    obtain ⟨hl,ha⟩ := Finset.mem_filter.mp (show a ∈ M from M.min'_mem hm)
    obtain ⟨hu,hb⟩ := Finset.mem_filter.mp (show b ∈ M from M.max'_mem hm)
    have h1 := (Finset.mem_Ioc.mp hl).1
    have h2 := (Finset.mem_Ioc.mp hu).2
    have hab : a ≤ b := M.min'_le b (M.max'_mem hm)
    have he : M = Finset.Ioc (a-1) b := by
      ext i
      rw [Finset.mem_Ioc]
      constructor
      · intro hi
        have hia : a ≤ i := M.min'_le _ hi
        exact ⟨by omega,M.le_max' _ hi⟩
      · rintro ⟨hia,hib⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hib.trans h2⟩,
          (le_min ha hb).trans (hp a i b h1 (by omega) hib h2)⟩
    rw [he]
    exact h _ _ (by omega) (by omega) h2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hm]
    simpa using hB

theorem single (f : ℕ → ℂ) (g : ℕ → ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg : ∀ i ∈ Finset.Ioc U Y, 0 ≤ g i ∧ g i ≤ L) (hp : Peak U Y g)
    (h : ∀ a b, U ≤ a → a < b → b ≤ Y → ‖∑ i ∈ Finset.Ioc a b, f i‖ ≤ B) :
    ‖∑ i ∈ Finset.Ioc U Y, (g i : ℂ) * f i‖ ≤ L*B := by
  simpa using mean ({()} : Finset Unit) (fun _ => f) g hB hL hg hp
    (fun a b ha hab hb => by simpa using h a b ha hab hb)

theorem shift (f : ℕ → ℂ) (h : ∀ N, ‖∑ i ∈ Finset.range N, f i‖ ≤ B)
    {a b : ℕ} (hab : a ≤ b) : ‖∑ i ∈ Finset.Ioc a b, f i‖ ≤ 2*B := by
  have he : Finset.Ioc a b = Finset.Ico (a+1) (b+1) := by
    ext i
    simp only [Finset.mem_Ioc,Finset.mem_Ico]
    omega
  rw [he, Finset.sum_Ico_eq_sub f (Nat.succ_le_succ hab), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))

theorem reciprocal (f : ℕ → ℂ) (h : ∀ N, ‖∑ i ∈ Finset.range N, f i‖ ≤ B)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg : ∀ i ∈ Finset.Ioc U Y, (i:ℝ)⁻¹ ≤ L) :
    ‖∑ i ∈ Finset.Ioc U Y, (↑((i:ℝ)⁻¹) : ℂ) * f i‖ ≤ L*(2*B) := by
  refine single f (fun i => (i:ℝ)⁻¹) (by positivity) hL
    (fun i hi => ⟨by positivity, hg i hi⟩) ?_ (fun _ _ _ hab _ => shift f h hab.le)
  intro a b c ha hab hbc _
  refine (min_le_right _ _).trans ?_
  simp only [← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < b by omega))
    (Nat.cast_le.mpr hbc)

end BPSW.SieveInterval

#check @BPSW.SieveInterval.mean
#check @BPSW.SieveInterval.single
#check @BPSW.SieveInterval.shift
#check @BPSW.SieveInterval.reciprocal
#print axioms BPSW.SieveInterval.mean
#print axioms BPSW.SieveInterval.single
#print axioms BPSW.SieveInterval.shift
#print axioms BPSW.SieveInterval.reciprocal
