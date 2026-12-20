import BPSW.PoolSeries
import BPSW.PoolEnergy
import BPSW.PoolEuler
import BPSW.PoolLarge

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolSelect

open BPSW.PoolEnergy BPSW.PoolCarrier
namespace BPSW.PoolNumeric

variable {X L D R Q : ℕ} {S : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ} {A H C : ℝ}

theorem overlap (s : Data b w X) (cov : PoolShort.Cover b L)
    (hw : ∀ i ∈ b.I, (w i).card ≤ D) (hr : ∀ i ∈ b.I, modulus (w i) ≤ R)
    (ht : ∀ i ∈ b.I, (2:ℝ)^(labels b i).card / L ≤ H) :
    cost (draw b) (PoolTrim.common w) ≤
      (b.I.card:ℝ) * ((R:ℝ)/b.ρ + (2:ℝ)^D * X * (1 + Real.log L + H)) := by
  obtain ⟨i,hi⟩ := b.nonempty
  have hn := Real.log_nonneg (by exact_mod_cast cov.pos : (1:ℝ) ≤ L)
  have hh : 0 ≤ H := le_trans (by positivity) (ht i hi)
  exact PoolWeighted.price_bound s (by positivity) hw hr fun j hj =>
    (PoolSeries.upper cov hj).trans (add_le_add le_rfl (ht j hj))

theorem energy (s : Data b w X) (cov : PoolShort.Cover b L) (hx : 1 ≤ X) (hi : ∀ i ∈ b.I, w i ⊆ S)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hw : ∀ i ∈ b.I, (w i).card ≤ D)
    (ht : ∀ i ∈ b.I, (2:ℝ)^(labels b i).card / L ≤ H)
    (hq : 0 < Q) (hu : ∀ m ≤ Q, IsPrimePow m →
      (∑ r ∈ PoolCarrier.progression S m, 1/(r:ℝ)) ≤ C/m)
    (hr : ∀ F ∈ front b L, ∀ r ∈ S,
      (HitPool.links (active b F) w r:ℝ) ≤ (A * factor F) * (1/(r:ℝ))) :
    cost (draw b) (logsum w) ≤
      (b.I.card:ℝ) * (((D:ℝ)^2*Real.log X)/b.ρ + X*((D:ℝ)^2*Real.log X)*H) +
      (A^2 * (24*C^2+24*(1+Real.log X)^2/Q)) * Real.exp 16 := by
  have ht' (i) (h : i ∈ b.I) := (PoolShort.long_bound cov h).trans (ht i h)
  refine (PoolEnergy.price_bound s cov hx hi hs hw ht' hr).trans (add_le_add le_rfl ?_)
  have hg : 0 ≤ PoolCarrier.price X S :=
    Finset.sum_nonneg fun m _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have he : multiplier b ≤ Real.exp 16 :=
    PoolEuler.bound (fun r h => (s.prime r h).one_lt)
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg A) hg)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (PoolLarge.price_bound hs hq hu) (sq_nonneg _)) (Real.exp_pos _).le)

end BPSW.PoolNumeric

#check @BPSW.PoolNumeric.overlap
#check @BPSW.PoolNumeric.energy
#print axioms BPSW.PoolNumeric.overlap
#print axioms BPSW.PoolNumeric.energy
