import BPSW.PoolShort

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolShort

namespace BPSW.PoolSeries

variable {L i : ℕ} {b : Base} (s : Cover b L)
include s

theorem small_sum (hi : i ∈ b.I) :
    (∑ F ∈ (labels b i).powerset.filter (fun F => modulus F ≤ L),
      rate b.p F / (modulus F:ℝ)) ≤ 1 + Real.log L := by
  let V := (labels b i).powerset.filter fun F => modulus F ≤ L
  have hp (F) (hF : F ∈ V) : F ⊆ b.M :=
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1).trans (small hi)
  have he (F) (hF : F ∈ V) : Primes F := fun _ h => s.prime _ (hp F hF h)
  have hinj : Set.InjOn modulus (V : Set (Finset ℕ)) := by
    intro F hF G hG h
    exact (Nat.primeFactors_prod (he F hF)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (he G hG)))
  have hs : V.image modulus ⊆ Finset.Icc 1 L := by
    intro n hn
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨PoolResidue.pos (he F hF),(Finset.mem_filter.mp hF).2⟩
  calc
    _ = ∑ n ∈ V.image modulus, (n:ℝ)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [PoolShort.unit s (hp F hF) (Finset.mem_filter.mp hF).2,one_div]
    _ ≤ ∑ n ∈ Finset.Icc 1 L, (n:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = (harmonic L:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log L

theorem upper (hi : i ∈ b.I) :
    PoolWeighted.harmonic b i ≤ 1 + Real.log L + (2:ℝ)^(labels b i).card / L := by
  rw [PoolWeighted.harmonic,← Finset.sum_filter_add_sum_filter_not
    (labels b i).powerset (fun F => modulus F ≤ L)]
  exact add_le_add (small_sum s hi) (long_bound s hi)

end BPSW.PoolSeries

#check @BPSW.PoolSeries.small_sum
#check @BPSW.PoolSeries.upper
#print axioms BPSW.PoolSeries.small_sum
#print axioms BPSW.PoolSeries.upper
