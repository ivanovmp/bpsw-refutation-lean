import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

set_option Elab.async false

open scoped Classical

namespace BPSW.MinorMesh

/-- A predicate containing the open interval and contained in the closed
interval has the same mesh count up to an error of two, regardless of the
endpoint conventions. -/
theorem bound (a b x y : ℝ) (hx : 0 < x) (F : ℝ → Prop)
    (hF : ∀ z, F z → a ≤ z ∧ z ≤ b)
    (h : ∀ z, a < z → z < b → F z)
    (S : Finset ℕ) (hS : ∀ i : ℕ, F (((i:ℝ)+y)/x) → i ∈ S)
    (hleft : -1 ≤ x*a-y) :
    |((S.filter fun i : ℕ => F (((i:ℝ)+y)/x)).card:ℝ) - x*max (b-a) 0| ≤ 2 := by
  let U := S.filter fun i : ℕ => F (((i:ℝ)+y)/x)
  change |(U.card:ℝ) - x*max (b-a) 0| ≤ 2
  by_cases hab : a ≤ b
  · let A := x*a-y
    let B := x*b-y
    have hAB : A ≤ B := by
      dsimp only [A, B]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hab hx.le) y
    have hfloor : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_mono hAB
    have hfloorA : (-1:ℤ) ≤ ⌊A⌋ := Int.le_floor.mpr (by exact_mod_cast hleft)
    have hUpper : U.card ≤ (Finset.Icc ⌊A⌋ ⌊B⌋).card := by
      apply Finset.card_le_card_of_injOn (fun i : ℕ => (i:ℤ))
      · intro i hi
        have hz := hF _ (Finset.mem_filter.mp hi).2
        have ha := (le_div_iff₀ hx).mp hz.1
        have hb := (div_le_iff₀ hx).mp hz.2
        have hAi : A ≤ (i:ℝ) := by dsimp only [A]; linarith only [ha]
        have hiB : (i:ℝ) ≤ B := by dsimp only [B]; linarith only [hb]
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact_mod_cast (Int.floor_le A).trans hAi
        · exact Int.le_floor.mpr (by simpa only [Int.cast_natCast] using hiB)
      · intro i _ j _ hij
        change (i:ℤ) = (j:ℤ) at hij
        exact_mod_cast hij
    have hLower : (Finset.Ico (⌊A⌋+1) ⌊B⌋).card ≤ U.card := by
      have hnonneg (i : ℤ) (hi : i ∈ Finset.Ico (⌊A⌋+1) ⌊B⌋) : 0 ≤ i := by
        have hlo := (Finset.mem_Ico.mp hi).1
        omega
      apply Finset.card_le_card_of_injOn Int.toNat
      · intro i hi
        have hvals : (i.toNat:ℤ) = i := Int.toNat_of_nonneg (hnonneg i hi)
        have hre : (i.toNat:ℝ) = (i:ℝ) := by exact_mod_cast hvals
        obtain ⟨hli, hir⟩ := Finset.mem_Ico.mp hi
        have hlr : (⌊A⌋:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast hli
        have hrr : (i:ℝ) < (⌊B⌋:ℝ) := by exact_mod_cast hir
        have hAi : A < (i.toNat:ℝ) := by rw [hre]; exact (Int.lt_floor_add_one A).trans_le hlr
        have hiB : (i.toNat:ℝ) < B := by rw [hre]; exact hrr.trans_le (Int.floor_le B)
        have hmem : F (((i.toNat:ℝ)+y)/x) := by
          apply h
          · apply (lt_div_iff₀ hx).mpr
            dsimp only [A] at hAi
            linarith only [hAi]
          · apply (div_lt_iff₀ hx).mpr
            dsimp only [B] at hiB
            linarith only [hiB]
        exact Finset.mem_filter.mpr ⟨hS _ hmem, hmem⟩
      · intro i hi j hj hij
        have he := congrArg (fun k : ℕ => (k:ℤ)) hij
        change (i.toNat:ℤ) = (j.toNat:ℤ) at he
        simpa only [Int.toNat_of_nonneg (hnonneg i hi), Int.toNat_of_nonneg (hnonneg j hj)] using he
    rw [Int.card_Icc] at hUpper
    rw [Int.card_Ico] at hLower
    have hu : (U.card:ℤ) ≤ ⌊B⌋+1-⌊A⌋ := by omega
    have hl : ⌊B⌋-(⌊A⌋+1) ≤ (U.card:ℤ) := by omega
    have hur : (U.card:ℝ) ≤ (⌊B⌋:ℝ)+1-(⌊A⌋:ℝ) := by exact_mod_cast hu
    have hlr : (⌊B⌋:ℝ)-((⌊A⌋:ℝ)+1) ≤ (U.card:ℝ) := by exact_mod_cast hl
    have hdist : x*(b-a) = B-A := by
      dsimp only [A, B]
      rw [mul_sub]
      linarith
    rw [max_eq_left (sub_nonneg.mpr hab), hdist]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hlr, Int.floor_le A, Int.lt_floor_add_one B]
    · linarith only [hur, Int.floor_le B, Int.lt_floor_add_one A]
  · have hU : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ha, hb⟩ := hF _ (Finset.mem_filter.mp hi).2
      exact hab (ha.trans hb)
    simp [hU, max_eq_right (sub_nonpos.mpr (le_of_not_ge hab))]

end BPSW.MinorMesh

#check @BPSW.MinorMesh.bound
#print axioms BPSW.MinorMesh.bound
