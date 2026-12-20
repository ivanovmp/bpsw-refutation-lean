import BPSW.Executable
import Mathlib.Data.Nat.Fib.Basic

namespace BPSW.FibonacciQuotientRank

theorem cast_fib_eq_lucasU (N k : ℕ) :
    (Nat.fib k : ZMod N) = lucasU 1 (-1) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih ih' =>
      rw [Nat.fib_add_two, Nat.cast_add, ih, ih', lucasU_step]
      ring

private theorem divisor_le_half_of_ne {m g : ℕ} (hm : 0 < m)
    (hd : g ∣ m) (hne : g ≠ m) : g ≤ m / 2 := by
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra hb
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp at hk
      omega
    · simp at hk
      exact hne hk.symm
  have hTwo : g * 2 ≤ m := by
    rw [hk]
    exact Nat.mul_le_mul_left g hk2
  omega

/-- A quotient of Fibonacci values at indices ut and t, with u at least
five, can divide a Fibonacci term only at a multiple of ut. -/
theorem fib_quotient_index_dvd {N u t s : ℕ} (hu : 5 ≤ u) (ht : 0 < t)
    (hProduct : N * Nat.fib t = Nat.fib (u * t)) (hDvd : N ∣ Nat.fib s) :
    u * t ∣ s := by
  let m := u * t
  let g := m.gcd s
  have hmt : 5 * t ≤ m := Nat.mul_le_mul_right t hu
  have hm : 0 < m := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hm
  have hgDvd : g ∣ m := Nat.gcd_dvd_left _ _
  have hGcdFib : N ∣ Nat.fib g := by
    dsimp [g]
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd ⟨Nat.fib t, hProduct.symm⟩ hDvd
  by_contra hb
  have hgNe : g ≠ m := by
    intro he
    have h := Nat.gcd_dvd_right m s
    change g ∣ s at h
    rw [he] at h
    exact hb h
  have hHalf := divisor_le_half_of_ne hm hgDvd hgNe
  have hNle : N ≤ Nat.fib (m / 2) :=
    (Nat.le_of_dvd (Nat.fib_pos.mpr hg) hGcdFib).trans (Nat.fib_mono hHalf)
  have hPositive : 0 < Nat.fib (t + 1) * Nat.fib (m / 2 + 1) :=
    Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
  have hStrict : Nat.fib t * Nat.fib (m / 2) < Nat.fib m := by
    apply lt_of_lt_of_le _ (Nat.fib_mono (show t + m / 2 + 1 ≤ m by omega))
    rw [Nat.fib_add]
    omega
  have hWeak := Nat.mul_le_mul_left (Nat.fib t) hNle
  rw [mul_comm (Nat.fib t) N, hProduct] at hWeak
  exact hStrict.not_ge hWeak

/-- The Fibonacci quotient has exact index divisibility, in both directions. -/
theorem fib_quotient_dvd_iff_index_multiple {N u t s : ℕ} (hu : 5 ≤ u) (ht : 0 < t)
    (hProduct : N * Nat.fib t = Nat.fib (u * t)) :
    N ∣ Nat.fib s ↔ u * t ∣ s := by
  refine ⟨fib_quotient_index_dvd hu ht hProduct, ?_⟩
  intro hs
  exact (show N ∣ Nat.fib (u * t) from ⟨Nat.fib t, hProduct.symm⟩).trans
    (Nat.fib_dvd (u * t) s hs)

theorem fib_quotient_ne_two {N u t : ℕ} (hu : 5 ≤ u) (ht : 0 < t)
    (hProduct : N * Nat.fib t = Nat.fib (u * t)) : N ≠ 2 := by
  intro hN
  have hDvd : N ∣ Nat.fib 3 := hN ▸ (by decide : 2 ∣ Nat.fib 3)
  have hIndex := fib_quotient_index_dvd hu ht hProduct hDvd
  have hLower := Nat.mul_le_mul_right t hu
  have hUpper := Nat.le_of_dvd (by decide) hIndex
  omega

/-- The ordinary Lucas row at Q = -1 forces the full quotient index
to divide the input successor. -/
theorem fib_quotient_index_dvd_succ_of_ordinary_lucas {N u t : ℕ}
    (hu : 5 ≤ u) (ht : 0 < t) (hProduct : N * Nat.fib t = Nat.fib (u * t))
    (hL : OrdinaryLucas N 1 (-1)) : u * t ∣ N + 1 := by
  apply fib_quotient_index_dvd hu ht hProduct
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [cast_fib_eq_lucasU]
  exact hL

/-- The same index condition holds for the original WW Boolean at the
literal first Selfridge selector. -/
theorem fib_quotient_index_dvd_succ_of_original_WW_first_five {N u t : ℕ}
    (hu : 5 ≤ u) (ht : 0 < t) (hProduct : N * Nat.fib t = Nat.fib (u * t))
    (hk : Selected N 0) (hWW : bpswWW N = true) : u * t ∣ N + 1 := by
  rcases (bpswWW_spec N).mp hWW with ht2 | ⟨k, hg, _, hL⟩
  · exact (fib_quotient_ne_two hu ht hProduct ht2).elim
  have he := selected_unique hg.2.2.2.1 hk
  subst k
  apply fib_quotient_index_dvd_succ_of_ordinary_lucas hu ht hProduct
  simpa only [show selfridgeQ 0 = -1 by decide, Int.cast_neg, Int.cast_one] using hL

#check @cast_fib_eq_lucasU
#check @fib_quotient_index_dvd
#check @fib_quotient_dvd_iff_index_multiple
#check @fib_quotient_ne_two
#check @fib_quotient_index_dvd_succ_of_ordinary_lucas
#check @fib_quotient_index_dvd_succ_of_original_WW_first_five

#print axioms cast_fib_eq_lucasU
#print axioms fib_quotient_index_dvd
#print axioms fib_quotient_dvd_iff_index_multiple
#print axioms fib_quotient_ne_two
#print axioms fib_quotient_index_dvd_succ_of_ordinary_lucas
#print axioms fib_quotient_index_dvd_succ_of_original_WW_first_five

end BPSW.FibonacciQuotientRank
