import BPSW.OldBernoulliClass
import Mathlib.Algebra.BigOperators.Pi

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.OldJointClass

open BPSW.JointBernoulli BPSW.OldBernoulliClass

variable {ι G H : Type*} [CommGroup G] [CommGroup H] [Fintype H]

/-- Summing the joint product classes above a fixed first coordinate
recovers its original Bernoulli mass. -/
theorem sum_joint_mass_eq (A : Finset ι) (p : ℝ) (b : ι → G) (b' : ι → H) (g : G) :
    (∑ h : H, mass A p (fun i => (b i, b' i)) (g, h)) = mass A p b g := by
  let F := A.powerset.filter (fun J => (∏ i ∈ J, b i) = g)
  have hFilter (h : H) :
      A.powerset.filter (fun J => (∏ i ∈ J, (b i, b' i)) = (g, h)) =
        F.filter (fun J => (∏ i ∈ J, b' i) = h) := by
    ext J
    simp only [F, Finset.mem_filter, ← prod_mk_prod, Prod.mk.injEq, and_assoc]
  unfold mass
  simp_rw [hFilter]
  exact Finset.sum_fiberwise_of_maps_to
    (fun J _ => Finset.mem_univ (∏ i ∈ J, b' i)) _

/-- Some later product class carries at least the average joint mass.
The per-index inclusion bound for the old class grows by at most the
order of the later group. -/
theorem exists_joint_mass_class (A : Finset ι) (p : ℝ) (b : ι → G) (b' : ι → H) (g : G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hMarginal : ∀ i ∈ A,
      (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
        bernoulliWeight A (fun _ => p) J) ≤ 2 * p * mass A p b g) :
    ∃ h : H, mass A p b g / (Fintype.card H : ℝ) ≤
      mass A p (fun i => (b i, b' i)) (g, h) ∧
      ∀ i ∈ A,
        (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, (b k, b' k)) = (g, h)),
          bernoulliWeight A (fun _ => p) J) ≤
        (2 * p * (Fintype.card H : ℝ)) * mass A p (fun i => (b i, b' i)) (g, h) := by
  let d : ℝ := Fintype.card H
  have hd : 0 < d := by
    change 0 < (Fintype.card H : ℝ)
    exact_mod_cast Fintype.card_pos
  have hAverage : ∃ h : H, mass A p b g / d ≤ mass A p (fun i => (b i, b' i)) (g, h) := by
    by_contra! hSmall
    have hlt : (∑ h : H, mass A p (fun i => (b i, b' i)) (g, h)) <
        ∑ _h : H, mass A p b g / d :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ => hSmall h)
    rw [sum_joint_mass_eq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hlt
    change mass A p b g < d * (mass A p b g / d) at hlt
    rw [mul_comm d, div_mul_cancel₀ _ hd.ne'] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨h, hh⟩ := hAverage
  refine ⟨h, hh, ?_⟩
  intro i hi
  have hWeight (J : Finset ι) : 0 ≤ bernoulliWeight A (fun _ => p) J :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => hp))
      (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hp1))
  have hs : A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, (b k, b' k)) = (g, h)) ⊆
      A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g) := by
    intro J hJ
    obtain ⟨hJA, hiJ, hProd⟩ := Finset.mem_filter.mp hJ
    rw [← prod_mk_prod] at hProd
    exact Finset.mem_filter.mpr ⟨hJA, hiJ, congrArg Prod.fst hProd⟩
  calc
    _ ≤ ∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
        bernoulliWeight A (fun _ => p) J :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun J _ _ => hWeight J)
    _ ≤ 2 * p * mass A p b g := hMarginal i hi
    _ ≤ _ := by
      have hMass := (div_le_iff₀ hd).mp hh
      change 2 * p * mass A p b g ≤
        (2 * p * d) * mass A p (fun i => (b i, b' i)) (g, h)
      rw [mul_assoc (2 * p) d, mul_comm d]
      exact mul_le_mul_of_nonneg_left hMass (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp)

end BPSW.OldJointClass

#check @BPSW.OldJointClass.sum_joint_mass_eq
#check @BPSW.OldJointClass.exists_joint_mass_class
#print axioms BPSW.OldJointClass.sum_joint_mass_eq
#print axioms BPSW.OldJointClass.exists_joint_mass_class
