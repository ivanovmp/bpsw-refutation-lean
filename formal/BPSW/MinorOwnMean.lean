import BPSW.MinorDifference
import BPSW.MinorCylinder

set_option Elab.async false

open scoped BigOperators Classical ComplexConjugate

namespace BPSW.MinorOwnMean

open MinorSwapMean (World splice ave)
open MinorOrbit (pair sqNorm)

variable {P S : Finset ℕ}

/-- An average of a function supported on fixed values of the resampled
coordinates evaluates the function at those values, with cylinder weight. -/
theorem apply_eq (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p) (w : World P) :
    ave S f w = (↑(∏ p ∈ S, 1/((p:ℝ)+1)):ℂ)*f (splice S w ω₀) := by
  let good (v : World P) := ∀ p : ↥P, p.val ∈ S → v p = ω₀ p
  let C := (Finset.univ : Finset (World P)).filter good
  have hterm (v : World P) :
      f (splice S w v) = if good v then f (splice S w ω₀) else 0 := by
    by_cases hv : good v
    · have he : splice S w v = splice S w ω₀ := by
        funext p
        by_cases hp : p.val ∈ S
        · simpa only [splice, if_pos hp] using hv p hp
        · simp only [splice, if_neg hp]
      rw [he, if_pos hv]
    · rw [if_neg hv]
      by_contra hn
      apply hv
      intro p hp
      simpa only [splice, if_pos hp] using hf (splice S w v) hn p hp
  have hsum : (∑ v, f (splice S w v)) = (C.card:ℂ)*f (splice S w ω₀) := by
    calc
      _ = ∑ v ∈ C, f (splice S w ω₀) := by
        dsimp only [C]
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun v _ => hterm v
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcount : (C.card:ℂ)/(Fintype.card (World P):ℂ) =
      (↑(∏ p ∈ S, 1/((p:ℝ)+1)):ℂ) := by
    have h := congrArg (fun x : ℝ => (x:ℂ)) (MinorCylinder.fraction P S hS ω₀)
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Finset.card_univ] using h
  rw [ave, hsum, ← hcount, div_mul_eq_mul_div]

theorem on_support (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p)
    {w : World P} (hw : f w ≠ 0) :
    ave S f w = (↑(∏ p ∈ S, 1/((p:ℝ)+1)):ℂ)*f w := by
  have he : splice S w ω₀ = w := by
    funext p
    by_cases hp : p.val ∈ S
    · simpa only [splice, if_pos hp] using (hf w hw p hp).symm
    · simp only [splice, if_neg hp]
  rw [apply_eq hS ω₀ f hf, he]

theorem pair_eq (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p) :
    pair (ave S f) f = (↑((∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm f):ℂ) := by
  rw [Complex.ofReal_mul, ← MinorDifference.pair_self]
  simp only [pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : f w = 0
  · simp only [hw, mul_zero]
  · rw [on_support hS ω₀ f hf hw, map_mul, Complex.conj_ofReal, mul_assoc]

theorem sqNorm_eq (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p) :
    sqNorm (ave S f) = (∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm f := by
  apply Complex.ofReal_injective
  rw [← MinorDifference.pair_self, ← MinorSwapMean.self S (ave S f) f,
    MinorSwapMean.compose, Finset.union_self, pair_eq hS ω₀ f hf]

theorem bound (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p) :
    sqNorm (ave S f) ≤ (∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm f :=
  (sqNorm_eq hS ω₀ f hf).le

end BPSW.MinorOwnMean

#check @BPSW.MinorOwnMean.apply_eq
#check @BPSW.MinorOwnMean.on_support
#check @BPSW.MinorOwnMean.pair_eq
#check @BPSW.MinorOwnMean.sqNorm_eq
#check @BPSW.MinorOwnMean.bound
#print axioms BPSW.MinorOwnMean.apply_eq
#print axioms BPSW.MinorOwnMean.on_support
#print axioms BPSW.MinorOwnMean.pair_eq
#print axioms BPSW.MinorOwnMean.sqNorm_eq
#print axioms BPSW.MinorOwnMean.bound
