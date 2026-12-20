import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators

namespace BPSW.MarkCancel

private theorem abs_dvd {m : ℕ} {a : ℤ} :
    (2 : ℤ)^m ∣ a ↔ (2 : ℕ)^m ∣ a.natAbs := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (Int.dvd_natAbs.symm.trans Int.natCast_dvd_natCast :
      (↑((2 : ℕ)^m) : ℤ) ∣ a ↔ (2 : ℕ)^m ∣ a.natAbs)

theorem cancel {x y : ℤ} {m h : ℕ} (hxy : (2 : ℤ)^m ∣ x*y)
    (hx : ¬(2 : ℤ)^h ∣ x) : (2 : ℤ)^(m-h) ∣ y := by
  by_cases hy : y = 0
  · simp [hy]
  have hx₀ : x.natAbs ≠ 0 := fun hz => hx (by simp [Int.natAbs_eq_zero.mp hz])
  have hy₀ : y.natAbs ≠ 0 := fun hz => hy (Int.natAbs_eq_zero.mp hz)
  have hvx : x.natAbs.factorization 2 < h := by
    apply lt_of_not_ge
    intro hv
    exact hx (abs_dvd.mpr ((Nat.prime_two.pow_dvd_iff_le_factorization hx₀).mpr hv))
  have hxyN : (2 : ℕ)^m ∣ x.natAbs*y.natAbs := by
    simpa only [Int.natAbs_mul] using abs_dvd.mp hxy
  have hvxy := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hx₀ hy₀)).mp hxyN
  rw [Nat.factorization_mul hx₀ hy₀, Finsupp.add_apply] at hvxy
  exact abs_dvd.mpr ((Nat.prime_two.pow_dvd_iff_le_factorization hy₀).mpr (by omega))

private theorem cancel_finset {α : Type*} (F : Finset α) (f : α → ℤ) (y : ℤ) {m h : ℕ}
    (hd : (2 : ℤ)^m ∣ (∏ i ∈ F, f i)*y)
    (hu : ∀ i ∈ F, ¬(2 : ℤ)^h ∣ f i) :
    (2 : ℤ)^(m-h*F.card) ∣ y := by
  classical
  induction F using Finset.induction_on generalizing m with
  | empty => simpa only [Finset.prod_empty, one_mul, Finset.card_empty, mul_zero, Nat.sub_zero] using hd
  | @insert i F hi ih =>
    have hm : (2 : ℤ)^(m-h) ∣ (∏ j ∈ F, f j)*y :=
      cancel (by simpa only [Finset.prod_insert hi, mul_assoc] using hd)
        (hu i (Finset.mem_insert_self _ _))
    rw [Finset.card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm (h*F.card) h, ← Nat.sub_sub]
    exact ih hm (fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem root {k m h : ℕ} {y : Fin k → ℤ} (hk : 1 ≤ k)
    (hy : ∀ i j, i ≠ j → ¬(2 : ℤ)^h ∣ y i-y j) (z : ℤ)
    (hp : (2 : ℤ)^m ∣ ∏ i, (z-y i)) :
    ∃ i, (2 : ℤ)^(m-h*(k-1)) ∣ z-y i := by
  classical
  have hchoose : ∃ i : Fin k, ∀ j, j ≠ i → ¬(2 : ℤ)^h ∣ z-y j := by
    by_cases h : ∃ i : Fin k, (2 : ℤ)^h ∣ z-y i
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hji hj => hy i j hji.symm ?_⟩
      rw [show y i-y j = (z-y j)-(z-y i) by ring]
      exact dvd_sub hj hi
    · exact ⟨⟨0,hk⟩, fun j _ hj => h ⟨j,hj⟩⟩
  obtain ⟨i, hi⟩ := hchoose
  have hp' : (2 : ℤ)^m ∣ (∏ j ∈ Finset.univ.erase i, (z-y j))*(z-y i) := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact hp
  have hd := cancel_finset (Finset.univ.erase i) (fun j => z-y j) (z-y i) hp'
    (fun j hj => hi j (Finset.mem_erase.mp hj).1)
  exact ⟨i, by simpa only [Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin] using hd⟩

end BPSW.MarkCancel

#check @BPSW.MarkCancel.cancel
#check @BPSW.MarkCancel.root
#print axioms BPSW.MarkCancel.cancel
#print axioms BPSW.MarkCancel.root
