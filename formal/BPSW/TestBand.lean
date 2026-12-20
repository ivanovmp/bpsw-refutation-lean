import BPSW.TestUnion
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.JointBernoulli Real

namespace BPSW.TestBand

variable {ι β : Type*} [Fintype ι] [Nonempty ι]

/-- Exceptional primitive conductors in a single multiplicative interval
for a fixed twist. A label in the support must occur in at least one
of the two independent draws. -/
theorem rare (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (r : β → ℕ)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hp' : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (S : Finset ℕ) {F : ℝ}
    (hS : ∀ m ∈ S, F ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * F)
    (U : ℕ → Finset β) (hu : ∀ m ∈ S, U m ⊆ M)
    (hprod : ∀ m ∈ S, (∏ i ∈ U m, r i) = m)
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
    (∑ a ∈ M.powerset, ∑ d ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p d * (if ∃ m ∈ S, U m ⊆ a ∪ d then (1 : ℝ) else 0)) ≤
        F ^ (-68 / 100 : ℝ) := by
  have hf : 0 < F := zero_lt_one.trans_le hF
  have hc (m) (hm : m ∈ S) : (∏ i ∈ U m, (2 * p i)) ≤ F ^ (-89 / 100 : ℝ) := by
    calc
      _ ≤ ∏ i ∈ U m, (r i : ℝ) ^ (-89 / 100 : ℝ) :=
        Finset.prod_le_prod (fun i hi => mul_nonneg (by norm_num) (hp i (hu m hm hi)).1)
          (fun i hi => hsmall i (hu m hm hi))
      _ = (m : ℝ) ^ (-89 / 100 : ℝ) := by
        rw [Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg (r i)), ← Nat.cast_prod, hprod m hm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hf (hS m hm).1 (by norm_num)
  have hc' (m) (hm : m ∈ S) : 0 < m ∧ (m : ℝ) ≤ 2 * F :=
    ⟨by exact_mod_cast hf.trans_le (hS m hm).1, (hS m hm).2⟩
  have bound := ConductorScale.card_le b hinj hp' hx S hc' t ht hj hJ hF
    hscale hpop hjmax hJmax hlo hhi hlarge
  refine (TestUnion.family M p hp S U hu hc).trans ?_
  refine (mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg hf.le _)).trans ?_
  rw [← Real.rpow_add hf]
  norm_num

end BPSW.TestBand

#check @BPSW.TestBand.rare
#print axioms BPSW.TestBand.rare
