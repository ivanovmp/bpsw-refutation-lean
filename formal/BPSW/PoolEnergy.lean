import BPSW.PoolShort
import BPSW.PoolCarrier

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolSelect

namespace BPSW.PoolEnergy

variable {X L D : ℕ} {S : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ} {A H : ℝ}

noncomputable def factor (F : Finset ℕ) := ∏ r ∈ F, 4 / (r:ℝ)

noncomputable def multiplier (b : Base) :=
  ∏ r ∈ b.M, ((4/(r:ℝ))^2 + 1)

theorem euler (h : PoolShort.Cover b L) :
    (∑ F ∈ front b L, rate b.p F * (factor F)^2) ≤ multiplier b := by
  calc
    _ = ∑ F ∈ front b L, (factor F)^2 := by
      refine Finset.sum_congr rfl fun F hF => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_filter.mp hF
      rw [PoolShort.unit h (Finset.mem_powerset.mp hl) hu,one_mul]
    _ ≤ ∑ F ∈ b.M.powerset, (factor F)^2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = _ := by
      simp only [multiplier,factor,Finset.prod_add,Finset.prod_const_one,mul_one,Finset.prod_pow]

theorem single (hx : 1 ≤ X) (hi : ∀ i ∈ b.I, w i ⊆ S)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hw : ∀ i ∈ b.I, (w i).card ≤ D)
    (i) (hui : i ∈ b.I) (j) (huj : j ∈ b.I) :
    logsum w i j ≤ (D:ℝ)^2 * Real.log X := by
  have hp := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  calc
    _ ≤ ∑ _r ∈ w i, ∑ _s ∈ w j, Real.log X := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s _ => ?_
      obtain ⟨hl,hu⟩ := hs r (hi i hui hr)
      have hd : 0 < r-1 := by omega
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hd))
        (Nat.cast_le.mpr ((Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)).trans (by omega)))
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (hw i hui))
        (Nat.cast_le.mpr (hw j huj)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp

theorem price_bound (s : Data b w X) (cov : PoolShort.Cover b L) (hx : 1 ≤ X) (hi : ∀ i ∈ b.I, w i ⊆ S)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hw : ∀ i ∈ b.I, (w i).card ≤ D)
    (ht : ∀ i ∈ b.I, tail b i L ≤ H)
    (hr : ∀ F ∈ front b L, ∀ r ∈ S,
      (HitPool.links (active b F) w r:ℝ) ≤ (A * factor F) * (1/(r:ℝ))) :
    cost (draw b) (logsum w) ≤
      (b.I.card:ℝ) * (((D:ℝ)^2*Real.log X)/b.ρ + X*((D:ℝ)^2*Real.log X)*H) +
      (A^2 * PoolCarrier.price X S) * multiplier b := by
  have hp := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  have he (i j) : 0 ≤ logsum w i j := Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun t _ => PoolTransfer.kernel_nonneg r t
  refine (PoolSplit.split s (mul_nonneg (sq_nonneg _) hp) he (single hx hi hs hw) ht).trans
    (add_le_add le_rfl ?_)
  have hg : 0 ≤ PoolCarrier.price X S :=
    Finset.sum_nonneg fun m _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (euler cov) (mul_nonneg (sq_nonneg A) hg))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun F hF => ?_
  have h := PoolCarrier.bound (fun i h => hi i (Finset.mem_filter.mp h).1) hs (hr F hF)
  have hn := nonneg b s.fair (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
  exact (mul_le_mul_of_nonneg_left h hn).trans_eq (by ring)

end BPSW.PoolEnergy

#check @BPSW.PoolEnergy.euler
#check @BPSW.PoolEnergy.single
#check @BPSW.PoolEnergy.price_bound
#print axioms BPSW.PoolEnergy.euler
#print axioms BPSW.PoolEnergy.single
#print axioms BPSW.PoolEnergy.price_bound
