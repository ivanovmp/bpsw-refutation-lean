import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

set_option Elab.async false
open scoped BigOperators

namespace BPSW.PairExact

theorem exists_iff {a b M N J : ℕ} (ha : 0 < a) (_hb : 0 < b) (hc : a.Coprime b)
    (hM : 1 < M) (hN : 1 < N) (hJ : M-1 < a*(J+1)) :
    (∃ l ∈ Finset.Icc 1 J, M = 1+a*l ∧ N = 1+b*l) ↔ b*(M-1) = a*(N-1) := by
  constructor
  · rintro ⟨l, _, hm, hn⟩
    have hm' : M-1 = a*l := by omega
    have hn' : N-1 = b*l := by omega
    rw [hm', hn']
    ring
  · intro he
    have hd : a ∣ b*(M-1) := by
      rw [he]
      exact dvd_mul_right _ _
    obtain ⟨l, hl⟩ := hc.dvd_of_dvd_mul_left hd
    have hn : N-1 = b*l := by
      apply Nat.eq_of_mul_eq_mul_left ha
      calc
        _ = b*(M-1) := he.symm
        _ = _ := by rw [hl]; ring
    have hmul : 0 < a*l := by rw [← hl]; omega
    have hpos : 1 ≤ l := Nat.pos_of_mul_pos_left hmul
    have hlt : a*l < a*(J+1) := hl ▸ hJ
    have hle : l ≤ J := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
    exact ⟨l, Finset.mem_Icc.mpr ⟨hpos, hle⟩, by omega, by omega⟩

theorem sum {a b M N J : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hM : 1 < M) (hN : 1 < N) (hJ : M-1 < a*(J+1)) :
    (∑ l ∈ Finset.Icc 1 J, if M = 1+a*l ∧ N = 1+b*l then (1:ℝ) else 0) =
      if b*(M-1) = a*(N-1) then 1 else 0 := by
  have hh := exists_iff ha hb hc hM hN hJ
  by_cases he : b*(M-1) = a*(N-1)
  · obtain ⟨l, hl, hm, hn⟩ := hh.mpr he
    rw [if_pos he, Finset.sum_eq_single_of_mem l hl, if_pos ⟨hm, hn⟩]
    intro t _ hne
    apply if_neg
    intro ht
    exact hne (Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel (ht.1.symm.trans hm)))
  · rw [if_neg he]
    exact Finset.sum_eq_zero fun l hl => if_neg fun h => he (hh.mp ⟨l, hl, h⟩)

end BPSW.PairExact

#check @BPSW.PairExact.exists_iff
#check @BPSW.PairExact.sum
#print axioms BPSW.PairExact.exists_iff
#print axioms BPSW.PairExact.sum
