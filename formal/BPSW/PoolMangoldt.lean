import BPSW.PoolCoins
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.PoolMangoldt

private noncomputable def indicator (m r : ℕ) : ℝ := if m ∣ r-1 then 1 else 0

noncomputable def count (I : Finset ℕ) (w : ℕ → Finset ℕ) (m : ℕ) : ℝ :=
  ∑ i ∈ I, ∑ r ∈ w i, if m ∣ r-1 then 1 else 0

private theorem kernel_sum {r s X : ℕ} (hr : 1 < r) (hrX : r ≤ X) :
    PoolCosts.kernel r s =
      ∑ m ∈ Finset.Icc 1 X, vonMangoldt m * (indicator m r * indicator m s) := by
  let g := Nat.gcd (r-1) (s-1)
  have hp : 0 < r-1 := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have hFilter : (Finset.Icc 1 X).filter (fun m => m ∣ r-1 ∧ m ∣ s-1) = g.divisors := by
    ext m
    constructor
    · intro hm
      obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hm
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h₁ h₂,hg.ne'⟩
    · intro hm
      have hd := Nat.dvd_of_mem_divisors hm
      have hd₁ := hd.trans (Nat.gcd_dvd_left (r-1) (s-1))
      have hd₂ := hd.trans (Nat.gcd_dvd_right (r-1) (s-1))
      have hUpper := (Nat.le_of_dvd hp hd₁).trans ((Nat.sub_le r 1).trans hrX)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hg,hUpper⟩,
        hd₁,hd₂⟩
  change Real.log g = _
  rw [← vonMangoldt_sum, ← hFilter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun m _ => by
    by_cases h₁ : m ∣ r-1 <;> by_cases h₂ : m ∣ s-1 <;> simp [indicator,h₁,h₂]

/-- The arithmetic weight of each divisor is counted once for every
ordered pair of labels it divides after subtracting one. -/
theorem energy {X : ℕ} {I : Finset ℕ} {w : ℕ → Finset ℕ}
    (h : ∀ i ∈ I, ∀ r ∈ w i, 1 < r ∧ r ≤ X) :
    PoolCoins.energy I w = ∑ m ∈ Finset.Icc 1 X, vonMangoldt m * (count I w m)^2 := by
  let M := Finset.Icc 1 X
  let f (m r s : ℕ) := vonMangoldt m * (indicator m r * indicator m s)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ w i, ∑ s ∈ w j, ∑ m ∈ M, f m r s :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun _ _ =>
          kernel_sum (h i hi r hr).1 (h i hi r hr).2
    _ = ∑ i ∈ I, ∑ r ∈ w i, ∑ j ∈ I, ∑ s ∈ w j, ∑ m ∈ M, f m r s :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ m ∈ M, ∑ i ∈ I, ∑ r ∈ w i, ∑ j ∈ I, ∑ s ∈ w j, f m r s := by
      simp_rw [← Finset.sum_comm (s := M)]
    _ = _ := by
      refine Finset.sum_congr rfl fun m _ => ?_
      change _ = vonMangoldt m * (∑ i ∈ I, ∑ r ∈ w i, indicator m r)^2
      rw [pow_two]
      simp only [f, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by
          rw [mul_comm (indicator m r) (indicator m s)]

end BPSW.PoolMangoldt

#check @BPSW.PoolMangoldt.energy
#print axioms BPSW.PoolMangoldt.energy
