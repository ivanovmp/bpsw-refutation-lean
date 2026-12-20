import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

set_option Elab.async false
open scoped BigOperators

namespace BPSW.MarkPoint

def marks (P : Finset ℕ) (z : ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ z)

def ω (P : Finset ℕ) (z : ℕ) : ℕ :=
  (marks P z).card

noncomputable def localZ (P : Finset ℕ) (z : ℕ) : ℝ :=
  ∑ p ∈ marks P z, 1 / (1 + (ω P (z / p) : ℝ))

private theorem erase_subset {P : Finset ℕ} {p z : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p ∈ marks P z) :
    (marks P z).erase p ⊆ marks P (z / p) := by
  obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
  intro q hq
  obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
  obtain ⟨hqP, hqd⟩ := Finset.mem_filter.mp hq
  rw [← Nat.div_mul_cancel hd] at hqd
  refine Finset.mem_filter.mpr ⟨hqP, ((hP q hqP).dvd_mul.mp hqd).resolve_right ?_⟩
  intro hqp
  exact hne ((Nat.dvd_prime (hP p hpP)).mp hqp |>.resolve_left (hP q hqP).ne_one)

private theorem div_eq_erase {P : Finset ℕ} {p z : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p ∈ marks P z) (hsq : ¬ p ^ 2 ∣ z) :
    marks P (z / p) = (marks P z).erase p := by
  refine Finset.Subset.antisymm ?_ (erase_subset hP hp)
  have hd := (Finset.mem_filter.mp hp).2
  intro q hq
  obtain ⟨hqP, hqd⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
    ⟨hqP, hqd.trans (Nat.div_dvd_of_dvd hd)⟩⟩
  intro he
  subst q
  apply hsq
  simpa only [pow_two, Nat.div_mul_cancel hd] using
    (mul_dvd_mul hqd (dvd_refl p) : p * p ∣ (z / p) * p)

theorem bound {P : Finset ℕ} {z : ℕ} (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ localZ P z ∧ localZ P z ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun p _ => by positivity
  by_cases hn : (marks P z).Nonempty
  · have hc : 0 < ((marks P z).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hn
    calc
      localZ P z ≤ ∑ _p ∈ marks P z, 1 / ((marks P z).card : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hcard := Finset.card_le_card (erase_subset hP hp)
        rw [Finset.card_erase_of_mem hp] at hcard
        apply one_div_le_one_div_of_le hc
        have hNat : (marks P z).card ≤ 1 + ω P (z / p) := by
          change (marks P z).card ≤ 1 + (marks P (z / p)).card
          omega
        exact_mod_cast hNat
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hc.ne']
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    unfold localZ
    rw [he, Finset.sum_empty]
    exact zero_le_one

theorem eq_one {P : Finset ℕ} {z : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hn : (marks P z).Nonempty) (hsq : ∀ p ∈ P, ¬ p ^ 2 ∣ z) :
    localZ P z = 1 := by
  have hc : 0 < ((marks P z).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hn
  calc
    localZ P z = ∑ _p ∈ marks P z, 1 / ((marks P z).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hNat : 1 + ω P (z / p) = (marks P z).card := by
        unfold ω
        rw [div_eq_erase hP hp (hsq p (Finset.mem_filter.mp hp).1), Finset.card_erase_of_mem hp]
        have := Finset.card_pos.mpr hn
        omega
      have he : 1 + (ω P (z / p) : ℝ) = ((marks P z).card : ℝ) := by
        exact_mod_cast hNat
      rw [he]
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hc.ne']

end BPSW.MarkPoint

#check @BPSW.MarkPoint.bound
#check @BPSW.MarkPoint.eq_one
#print axioms BPSW.MarkPoint.bound
#print axioms BPSW.MarkPoint.eq_one
