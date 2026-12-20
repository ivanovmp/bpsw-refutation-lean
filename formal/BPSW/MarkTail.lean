import BPSW.SieveWindowNorm

set_option Elab.async false
open scoped BigOperators

namespace BPSW.MarkTail

theorem bound {S : Finset ℕ} {a : ℕ} (ha : 1 ≤ a) (hS : ∀ p ∈ S, a < p) :
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ)^2) ≤ 1 / (a : ℝ) := by
  have hw (p : ℕ) (hp : p ∈ S) (_ : (1 : ℝ) / (p : ℝ) ≠ 0) :
      a < p ∧ |(1 : ℝ) / (p : ℝ)| ≤ 1 / (p : ℝ) := by
    refine ⟨hS p hp, ?_⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ))]
  have hh := SieveWindowNorm.bound S (fun p => (1 : ℝ) / (p : ℝ)) a ha 1 hw
  simpa only [div_pow, one_pow] using hh

end BPSW.MarkTail

#check @BPSW.MarkTail.bound
#print axioms BPSW.MarkTail.bound
