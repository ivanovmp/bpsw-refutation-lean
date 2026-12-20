import BPSW.PoolClass
import BPSW.PoolScore
import BPSW.PoolTransfer

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.JointBernoulli BPSW.PoolClass
open BPSW.PoolCoins BPSW.PoolTrim

namespace BPSW.PoolSelect

variable (d : Draw)

abbrev Ω (d : Draw) := ↥(d.M.powerset)

noncomputable def prob (a : Ω d) := bernoulliWeight d.M d.p a.val

theorem scalar (f : Finset ℕ → ℝ) :
    (∑ a : Ω d, prob d a * f a.val) = expectation d.M d.p f :=
  Finset.sum_coe_sort d.M.powerset (fun a => bernoulliWeight d.M d.p a * f a)

noncomputable def logsum (w : ℕ → Finset ℕ) (i j : ℕ) :=
  ∑ r ∈ w i, ∑ s ∈ w j, PoolCosts.kernel r s

theorem choose (w : ℕ → Finset ℕ) {b c m : ℝ} (hb : 0 < b) (hc : 0 < c) (hm : 0 < m)
    (hW : cost d (common w) ≤ b*(d.I.card:ℝ)^2)
    (hG : cost d (logsum w) ≤ c*(d.I.card:ℝ)^2)
    (hL : ∀ i ∈ d.I, ((d.B ∩ d.U i).card:ℝ) + ∑ r ∈ d.B, d.p r ≤ m) :
    ∃ a ⊆ d.M, let R := hits d a
               size d ≤ 4*(R.card:ℝ) ∧ weight R w ≤ 16*b*(R.card:ℝ)^2 ∧
               energy R w ≤ 16*c*(R.card:ℝ)^2 ∧ ((d.B ∩ a).card:ℝ) ≤ 4*m := by
  let Z (a : Ω d) := ((hits d a.val).card:ℝ)
  let W (a : Ω d) := full (hits d a.val) (common w)
  let G (a : Ω d) := full (hits d a.val) (logsum w)
  let L (a : Ω d) := ((d.B ∩ a.val).card:ℝ)
  have ho (i j : ℕ) : 0 ≤ common w i j :=
    Finset.prod_nonneg fun r _ => Nat.cast_nonneg _
  have he (i j : ℕ) : 0 ≤ logsum w i j :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => PoolTransfer.kernel_nonneg r s
  have hcost (g : ℕ → ℕ → ℝ) (hg : ∀ i j, 0 ≤ g i j) {s : ℝ}
      (hs : cost d g ≤ s*(d.I.card:ℝ)^2) :
      ∑ a : Ω d, prob d a * full (hits d a.val) g ≤ s*(size d)^2 := by
    refine (scalar d (fun a => full (hits d a) g)).trans_le ((second d g hg).trans ?_)
    rw [size,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have ht : ∑ a : Ω d, prob d a = 1 :=
    (Finset.sum_coe_sort d.M.powerset (bernoulliWeight d.M d.p)).trans (total d.M d.p)
  have hz : size d ≤ ∑ a : Ω d, prob d a * Z a :=
    le_of_eq ((scalar d (fun a => ((hits d a).card:ℝ))).trans (first d)).symm
  have hl : ∑ a : Ω d, prob d a * (Z a * L a) ≤ size d*m :=
    (scalar d (fun a => ((hits d a).card:ℝ)*((d.B ∩ a).card:ℝ))).trans_le (quota d hL)
  obtain ⟨a,_,hh⟩ := PoolScore.select (prob d) Z W G L (fun a => positive d.hp _ a.property)
    (fun _ => Nat.cast_nonneg _) (fun _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ho i j)
    (fun _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => he i j)
    (fun _ => Nat.cast_nonneg _) ht (size_pos d) hb hc hm hz
    (hcost _ ho hW) (hcost _ he hG) hl
  exact ⟨a.val,Finset.mem_powerset.mp a.property,hh⟩

end BPSW.PoolSelect

#check @BPSW.PoolSelect.scalar
#check @BPSW.PoolSelect.choose
#print axioms BPSW.PoolSelect.scalar
#print axioms BPSW.PoolSelect.choose
