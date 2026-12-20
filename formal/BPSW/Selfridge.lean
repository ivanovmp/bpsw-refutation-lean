import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum

/-! Exact relational specification of the guarded Selfridge Method A selector.
No termination theorem or BPSW correctness theorem is assumed here. -/

namespace BPSW

def selfridgeD (k : ℕ) : ℤ := (-1 : ℤ) ^ k * (2 * k + 5 : ℕ)

def selfridgeQ (k : ℕ) : ℤ := (1 - selfridgeD k) / 4

def SelectedCore (n k : ℕ) : Prop :=
  jacobiSym (selfridgeD k) n = -1 ∧
    ∀ j < k, jacobiSym (selfridgeD j) n ≠ -1

def NoProperFactorAt (n j : ℕ) : Prop :=
  ¬ (1 < (selfridgeD j).natAbs.gcd n ∧ (selfridgeD j).natAbs.gcd n < n)

def Selected (n k : ℕ) : Prop :=
  SelectedCore n k ∧ ∀ j ≤ k, NoProperFactorAt n j

@[simp] theorem selfridgeD_natAbs (k : ℕ) : (selfridgeD k).natAbs = 2 * k + 5 := by
  simp only [selfridgeD, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, Int.natAbs_natCast, one_pow, one_mul]

theorem selectedCore_unique {n k l : ℕ} (hk : SelectedCore n k)
    (hl : SelectedCore n l) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact False.elim (hl.2 k h hk.1)
  · exact h
  · exact False.elim (hk.2 l h hl.1)

theorem selfridgeD_even (m : ℕ) : selfridgeD (2 * m) = 4 * (m : ℤ) + 5 := by
  norm_num [selfridgeD, pow_mul]
  ring

theorem selfridgeD_odd (m : ℕ) : selfridgeD (2 * m + 1) = -(4 * (m : ℤ) + 7) := by
  norm_num [selfridgeD, pow_add, pow_mul]
  ring

theorem selfridgeD_one_mod_four (k : ℕ) : selfridgeD k % 4 = 1 := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : k = 2 * m := by omega
    rw [hk, selfridgeD_even]
    omega
  · have hk : k = 2 * m + 1 := by omega
    rw [hk, selfridgeD_odd]
    omega

/-- The integer division defining Q is exact and gives the original discriminant. -/
theorem selfridge_discriminant (k : ℕ) : 1 - 4 * selfridgeQ k = selfridgeD k := by
  have hmod := selfridgeD_one_mod_four k
  have hdiv : (4 : ℤ) ∣ 1 - selfridgeD k := by omega
  have hcancel := Int.ediv_mul_cancel hdiv
  unfold selfridgeQ
  omega

theorem selected_unique {n k l : ℕ} (hk : Selected n k)
    (hl : Selected n l) : k = l :=
  selectedCore_unique hk.1 hl.1

theorem selectedCore_discriminant_ne_square {n k : ℕ} (h : SelectedCore n k)
    (a : ℤ) : selfridgeD k ≠ a ^ 2 := by
  intro heq
  have hj := h.1
  rw [heq, jacobiSym.pow_left] at hj
  rcases jacobiSym.trichotomy a n with hzero | hone | hneg
  · rw [hzero] at hj
    norm_num at hj
  · rw [hone] at hj
    norm_num at hj
  · rw [hneg] at hj
    norm_num at hj

theorem selectedCore_input_ne_square {n k : ℕ} (h : SelectedCore n k)
    (a : ℕ) : n ≠ a ^ 2 := by
  intro heq
  have hj := h.1
  rw [heq, jacobiSym.pow_right] at hj
  rcases jacobiSym.trichotomy (selfridgeD k) a with hzero | hone | hneg
  · rw [hzero] at hj
    norm_num at hj
  · rw [hone] at hj
    norm_num at hj
  · rw [hneg] at hj
    norm_num at hj

theorem selectedCore_not_nine (n : ℕ) : ¬ SelectedCore n 2 := by
  intro h
  apply selectedCore_discriminant_ne_square h 3
  norm_num [selfridgeD]

/-- Any proper factor found at an enumerated magnitude must occur after selection. -/
theorem selected_index_lt_of_proper_divisor {n k j : ℕ} (h : Selected n k)
    (hdiv : (2 * j + 5) ∣ n) (hlt : 2 * j + 5 < n) : k < j := by
  by_contra hnot
  have hle : j ≤ k := by omega
  have hguard := h.2 j hle
  have hgcd : (selfridgeD j).natAbs.gcd n = 2 * j + 5 := by
    rw [selfridgeD_natAbs, Nat.gcd_eq_left hdiv]
  apply hguard
  rw [hgcd]
  exact ⟨by omega, hlt⟩

theorem selected_abs_lt_of_proper_divisor {n k j : ℕ} (h : Selected n k)
    (hdiv : (2 * j + 5) ∣ n) (hlt : 2 * j + 5 < n) :
    (selfridgeD k).natAbs < 2 * j + 5 := by
  rw [selfridgeD_natAbs]
  have := selected_index_lt_of_proper_divisor h hdiv hlt
  omega

theorem no_selected_of_five_dvd {n : ℕ} (hdiv : 5 ∣ n) (hlt : 5 < n) :
    ∀ k, ¬ Selected n k := by
  intro k h
  have : k < 0 := selected_index_lt_of_proper_divisor (j := 0) h hdiv hlt
  omega

theorem selected_zero_of_seven_dvd {n k : ℕ} (h : Selected n k)
    (hdiv : 7 ∣ n) (hlt : 7 < n) : k = 0 := by
  have : k < 1 := selected_index_lt_of_proper_divisor (j := 1) h hdiv hlt
  omega

theorem selected_lt_two_of_eleven_dvd {n k : ℕ} (h : Selected n k)
    (hdiv : 11 ∣ n) (hlt : 11 < n) : k < 2 := by
  have hk : k < 3 := selected_index_lt_of_proper_divisor (j := 3) h hdiv hlt
  have hk2 : k ≠ 2 := by
    intro heq
    subst k
    exact selectedCore_not_nine n h.1
  omega

/-- The product of two earlier nonzero Jacobi values cannot be the first -1. -/
theorem selectedCore_not_product_of_earlier {n k i j : ℕ} (h : SelectedCore n k)
    (hi : i < k) (hj : j < k)
    (hiz : jacobiSym (selfridgeD i) n ≠ 0)
    (hjz : jacobiSym (selfridgeD j) n ≠ 0)
    (hprod : selfridgeD k = selfridgeD i * selfridgeD j) : False := by
  have hone_i : jacobiSym (selfridgeD i) n = 1 := by
    rcases jacobiSym.trichotomy (selfridgeD i) n with hz | ho | hm
    · exact False.elim (hiz hz)
    · exact ho
    · exact False.elim (h.2 i hi hm)
  have hone_j : jacobiSym (selfridgeD j) n = 1 := by
    rcases jacobiSym.trichotomy (selfridgeD j) n with hz | ho | hm
    · exact False.elim (hjz hz)
    · exact ho
    · exact False.elim (h.2 j hj hm)
  have hminus := h.1
  rw [hprod, jacobiSym.mul_left, hone_i, hone_j] at hminus
  norm_num at hminus

theorem selectedCore_not_product {n k i j : ℕ} (h : SelectedCore n k)
    (hi : i < k) (hj : j < k)
    (hprod : selfridgeD k = selfridgeD i * selfridgeD j) : False := by
  apply selectedCore_not_product_of_earlier h hi hj ?_ ?_ hprod
  · intro hz
    have hh := h.1
    rw [hprod, jacobiSym.mul_left, hz, zero_mul] at hh
    norm_num at hh
  · intro hz
    have hh := h.1
    rw [hprod, jacobiSym.mul_left, hz, mul_zero] at hh
    norm_num at hh

/-- 1065 = (-15)*(-71); both factors occur earlier in the exact sequence. -/
theorem selectedCore_not_1065 (n : ℕ) : ¬ SelectedCore n 530 := by
  intro h
  apply selectedCore_not_product (i := 5) (j := 33) h (by norm_num) (by norm_num)
  norm_num [selfridgeD]

#print axioms selected_abs_lt_of_proper_divisor
#print axioms selectedCore_not_1065

end BPSW
