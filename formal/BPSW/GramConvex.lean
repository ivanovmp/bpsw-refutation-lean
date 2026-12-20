import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option Elab.async false

open scoped BigOperators

namespace BPSW.GramConvex

def Between (E : Finset ℤ) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ n : ℤ, a ≤ n → n ≤ b → n ∈ E

/-- A finite interval of integers can be summed from its first entry. -/
theorem sum_range {E : Finset ℤ} (hE : Between E) (f : ℤ → ℂ) :
    ∃ a : ℤ, (∑ i ∈ E, f i) = ∑ k ∈ Finset.range E.card, f (a+(k:ℤ)) := by
  by_cases h : E.Nonempty
  · let a := E.min' h
    let b := E.max' h
    have he : E = Finset.Icc a b := by
      ext n
      rw [Finset.mem_Icc]
      exact ⟨fun hn => ⟨Finset.min'_le E _ hn, Finset.le_max' E _ hn⟩,
        fun hn => hE a (Finset.min'_mem E h) b (Finset.max'_mem E h) n hn.1 hn.2⟩
    refine ⟨a, ?_⟩
    rw [he, Int.card_Icc, Int.Icc_eq_finset_map, Finset.sum_map]
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  · refine ⟨0, ?_⟩
    simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty,
      Finset.range_zero, Finset.sum_empty]

theorem int_abs (m c : ℤ) {Z a n b : ℤ} (han : a ≤ n) (hnb : n ≤ b)
    (ha : |m*a+c| ≤ Z) (hb : |m*b+c| ≤ Z) : |m*n+c| ≤ Z := by
  rw [abs_le] at ha hb ⊢
  by_cases hm : 0 ≤ m
  · exact ⟨ha.1.trans (add_le_add_left (mul_le_mul_of_nonneg_left han hm) c),
      (add_le_add_left (mul_le_mul_of_nonneg_left hnb hm) c).trans hb.2⟩
  · have hm' : m ≤ 0 := (lt_of_not_ge hm).le
    exact ⟨hb.1.trans (add_le_add_left (mul_le_mul_of_nonpos_left hnb hm') c),
      (add_le_add_left (mul_le_mul_of_nonpos_left han hm') c).trans ha.2⟩

theorem real_Ioc (m c : ℝ) {a n b : ℤ} (han : a ≤ n) (hnb : n ≤ b)
    (ha : 1 < m*(a:ℝ)+c ∧ m*(a:ℝ)+c ≤ 2) (hb : 1 < m*(b:ℝ)+c ∧ m*(b:ℝ)+c ≤ 2) :
    1 < m*(n:ℝ)+c ∧ m*(n:ℝ)+c ≤ 2 := by
  have han' : (a:ℝ) ≤ n := by exact_mod_cast han
  have hnb' : (n:ℝ) ≤ b := by exact_mod_cast hnb
  by_cases hm : 0 ≤ m
  · exact ⟨ha.1.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left han' hm) c),
      (add_le_add_left (mul_le_mul_of_nonneg_left hnb' hm) c).trans hb.2⟩
  · have hm' : m ≤ 0 := (lt_of_not_ge hm).le
    exact ⟨hb.1.trans_le (add_le_add_left (mul_le_mul_of_nonpos_left hnb' hm') c),
      (add_le_add_left (mul_le_mul_of_nonpos_left han' hm') c).trans ha.2⟩

end BPSW.GramConvex

#check @BPSW.GramConvex.Between
#print axioms BPSW.GramConvex.Between
#check @BPSW.GramConvex.sum_range
#print axioms BPSW.GramConvex.sum_range
#check @BPSW.GramConvex.int_abs
#print axioms BPSW.GramConvex.int_abs
#check @BPSW.GramConvex.real_Ioc
#print axioms BPSW.GramConvex.real_Ioc
