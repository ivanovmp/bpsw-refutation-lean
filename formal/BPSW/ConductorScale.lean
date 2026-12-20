import BPSW.ConductorLarge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option Elab.async false
open scoped BigOperators Classical
open Real

namespace BPSW.ConductorScale

/-- All the size assumptions are finite inequalities. The window for j
allows rounding 2.3 log F / log x up to an integer. -/
theorem bounds {x j : ℕ} {N J F : ℝ} (hx : 1 ≤ x) (hj : 0 < j) (hN : 0 < N)
    (hJ : 0 < J) (hF : 1 ≤ F)
    (hscale : 100 * log 2 ≤ log F / 3)
    (hpop : 93 * log x ≤ 100 * log N)
    (hjmax : 200 * log j ≤ log x)
    (hJmax : 1000 * log J ≤ log x)
    (hlo : 23 * log F ≤ 10 * j * log x)
    (hhi : 100 * j * log x ≤ 231 * log F) :
    2 * (J ^ (4 * j) * j.factorial / N ^ j) * (4 * F ^ 2) ≤ 1 ∧
    2 * (J ^ (4 * j) * j.factorial / N ^ j) * ↑(x ^ j + 1 : ℕ) ≤
      F ^ (21 / 100 : ℝ) := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hF' : 0 < F := zero_lt_one.trans_le hF
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have hlf : log j.factorial ≤ (j : ℝ) * log j := by
    rw [← log_pow]
    exact log_le_log hfac (by exact_mod_cast j.factorial_le_pow)
  let A := J ^ (4 * j) * j.factorial / N ^ j
  have ha : 0 < A := by unfold A; positivity
  have hlog : 100 * log A ≤ -211 * log F := by
    have h1 := mul_le_mul_of_nonneg_left hpop hj'.le
    have h2 := mul_le_mul_of_nonneg_left hjmax hj'.le
    have h3 := mul_le_mul_of_nonneg_left hJmax hj'.le
    unfold A
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hfac.ne',
      log_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1,h2,h3,hlf,hlo,log_nonneg hF]
  have hx0 := zero_lt_one.trans_le hx'
  change 2 * A * (4 * F ^ 2) ≤ 1 ∧ 2 * A * _ ≤ _
  constructor
  · apply (log_le_log_iff (by positivity) zero_lt_one).mp
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by positivity) (by positivity),
      log_mul (by positivity) ha.ne', log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_one, Nat.cast_ofNat]
    linarith only [hlog, hscale, log_nonneg hF]
  · have hh : (↑(x ^ j + 1 : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ j := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, two_mul]
      exact add_le_add le_rfl (one_le_pow₀ hx')
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * A)).trans ?_
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) ha.ne',
      log_mul (by positivity) (by positivity), log_pow, log_rpow hF']
    linarith only [hlog, hhi, hscale, log_nonneg hF]

/-- The finite large-mean bound for the pure and mixed tests. -/
theorem card_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : ι → ℕ) (hinj : Function.Injective b) (hp : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (S : Finset ℕ) {F : ℝ}
    (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 2 * F)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) {j : ℕ} {J : ℝ}
    (hj : 0 < j) (hJ : 0 < J) (hF : 1 ≤ F)
    (hscale : 100 * log 2 ≤ log F / 3)
    (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hjmax : 200 * log j ≤ log x)
    (hJmax : 1000 * log J ≤ log x)
    (hlo : 23 * log F ≤ 10 * j * log x)
    (hhi : 100 * j * log x ≤ 231 * log F)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (S.card : ℝ) ≤ F ^ (21 / 100 : ℝ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hx' := (hp i).pos.trans_le (hx i)
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨hD,hX⟩ := bounds hx' hj hN hJ hF hscale hpop hjmax hJmax hlo hhi
  exact ConductorLarge.dyadic b hinj hp hx S hS t ht j hJ hlarge hD hX

end BPSW.ConductorScale

#check @BPSW.ConductorScale.bounds
#check @BPSW.ConductorScale.card_le
#print axioms BPSW.ConductorScale.bounds
#print axioms BPSW.ConductorScale.card_le
