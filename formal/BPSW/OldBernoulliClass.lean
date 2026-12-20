import BPSW.MasterThinning
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.OldBernoulliClass

open BPSW.JointBernoulli

variable {ι G : Type*} [CommGroup G]

/-- The probability of a product class under constant-probability Bernoulli
sampling of the indicated finite set of indices. -/
noncomputable def mass (A : Finset ι) (p : ℝ) (b : ι → G) (g : G) : ℝ :=
  ∑ J ∈ A.powerset.filter (fun J => (∏ i ∈ J, b i) = g), bernoulliWeight A (fun _ => p) J

private theorem weight_nonneg (A : Finset ι) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ι) :
    0 ≤ bernoulliWeight A (fun _ => p) J :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => hp))
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hp1))

/-- Including i and prescribing the product are equivalent to retaining i
and prescribing the shifted class on the remaining indices. -/
theorem mass_containing_eq (A : Finset ι) (p : ℝ) (b : ι → G) (g : G)
    {i : ι} (hi : i ∈ A) :
    (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
      bernoulliWeight A (fun _ => p) J) = p * mass (A.erase i) p b (g / b i) := by
  let V := (A.erase i).powerset.filter (fun J => (∏ k ∈ J, b k) = g / b i)
  have hAvoid (J : Finset ι) (hJ : J ∈ V) : i ∉ J := by
    intro hiJ
    exact (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 hiJ)).1 rfl
  have hProduct (J : Finset ι) (hJ : i ∉ J) :
      (∏ k ∈ insert i J, b k) = g ↔ (∏ k ∈ J, b k) = g / b i := by
    rw [Finset.prod_insert hJ, eq_div_iff_mul_eq'']
  have hImage : A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g) =
      V.image (insert i) := by
    ext J
    constructor
    · intro hJ
      obtain ⟨hJA, hiJ, hProd⟩ := Finset.mem_filter.mp hJ
      have hInv : insert i (J.erase i) = J := Finset.insert_erase hiJ
      have hTailProd : (∏ k ∈ J.erase i, b k) = g / b i :=
        (hProduct (J.erase i) (Finset.notMem_erase i J)).mp (hInv.symm ▸ hProd)
      apply Finset.mem_image.mpr
      refine ⟨J.erase i, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hTailProd⟩, hInv⟩
      intro k hk
      obtain ⟨hne, hkJ⟩ := Finset.mem_erase.mp hk
      exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_powerset.mp hJA) hkJ⟩
    · intro hJ
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hJ
      obtain ⟨hKA, hProd⟩ := Finset.mem_filter.mp hK
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        Finset.mem_insert_self _ _, (hProduct K (hAvoid K hK)).mpr hProd⟩
      exact Finset.insert_subset_iff.mpr ⟨hi, (Finset.mem_powerset.mp hKA).trans (Finset.erase_subset _ _)⟩
  have hInj : Set.InjOn (fun J : Finset ι => insert i J) (↑V : Set (Finset ι)) := by
    intro J hJ K hK hEq
    simpa only [Finset.erase_insert (hAvoid J hJ), Finset.erase_insert (hAvoid K hK)]
      using congrArg (fun U : Finset ι => U.erase i) hEq
  rw [hImage, Finset.sum_image hInj]
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hRest : A \ insert i J = A.erase i \ J := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
    tauto
  rw [bernoulliWeight, Finset.prod_insert (hAvoid J hJ), hRest, bernoulliWeight, mul_assoc]

variable [Fintype G]

/-- The masses of all product classes sum to one. -/
theorem sum_mass_eq_one (A : Finset ι) (p : ℝ) (b : ι → G) : ∑ g, mass A p b g = 1 := by
  calc
    _ = ∑ J ∈ A.powerset, bernoulliWeight A (fun _ => p) J := by
      unfold mass
      exact Finset.sum_fiberwise_of_maps_to
        (fun J _ => Finset.mem_univ (∏ i ∈ J, b i)) _
    _ = _ := by
      simpa using MasterThinning.sum_containing_eq_prod A ∅ (fun _ => p) (Finset.empty_subset A)

private theorem mass_le_one (A : Finset ι) (p : ℝ) (b : ι → G) (g : G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : mass A p b g ≤ 1 := by
  rw [← sum_mass_eq_one A p b]
  exact Finset.single_le_sum (f := mass A p b)
    (fun h _ => Finset.sum_nonneg fun J _ => weight_nonneg A p hp hp1 J) (Finset.mem_univ g)

/-- Maximizing the mass penalized by deleted coordinates produces one
class for the original labels and bounds the concentration of every
coordinate inside that class. -/
theorem exists_maximal_mass_class (B : Finset ι) (p : ℝ) (b : ι → G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (A : Finset ι) (g : G), A ⊆ B ∧
      (∀ A' ⊆ B, ∀ g' : G, (2 : ℝ) ^ A'.card * mass A' p b g' ≤
        (2 : ℝ) ^ A.card * mass A p b g) ∧
      (2 : ℕ) ^ (B \ A).card ≤ Fintype.card G ∧
      1 / (Fintype.card G : ℝ) ≤ mass A p b g ∧
      ∀ i ∈ A,
        (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
          bernoulliWeight A (fun _ => p) J) ≤ 2 * p * mass A p b g := by
  let d : ℝ := Fintype.card G
  have hd : 0 < d := by
    change 0 < (Fintype.card G : ℝ)
    exact_mod_cast Fintype.card_pos
  have hBase : ∃ g : G, 1 / d ≤ mass B p b g := by
    by_contra! h
    have hlt : (∑ g, mass B p b g) < ∑ _g : G, 1 / d :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => h g)
    rw [sum_mass_eq_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hlt
    change (1 : ℝ) < d * (1 / d) at hlt
    rw [← mul_div_assoc, mul_one, div_self hd.ne'] at hlt
    exact (lt_irrefl _ hlt)
  let score (q : Finset ι × G) : ℝ := (2 : ℝ) ^ q.1.card * mass q.1 p b q.2
  obtain ⟨⟨A, g⟩, hA, hMax⟩ := Finset.exists_max_image (B.powerset.product Finset.univ) score
    ⟨(B, 1), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), Finset.mem_univ _⟩⟩
  have hAB : A ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hA).1
  have hMax' (A' : Finset ι) (hA' : A' ⊆ B) (g' : G) :
      (2 : ℝ) ^ A'.card * mass A' p b g' ≤ (2 : ℝ) ^ A.card * mass A p b g :=
    hMax (A', g') (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA', Finset.mem_univ _⟩)
  obtain ⟨g₀, hg₀⟩ := hBase
  have hCompare : (2 : ℝ) ^ B.card * (1 / d) ≤ (2 : ℝ) ^ A.card * mass A p b g :=
    (mul_le_mul_of_nonneg_left hg₀ (by positivity)).trans (hMax' B (Finset.Subset.refl _) g₀)
  have hPow : 0 < (2 : ℝ) ^ A.card := by positivity
  have hMass : 1 / d ≤ mass A p b g := by
    apply le_of_mul_le_mul_left _ hPow
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.card_le_card hAB))
      (div_nonneg zero_le_one hd.le)).trans hCompare
  have hDeleted : (2 : ℕ) ^ (B \ A).card ≤ Fintype.card G := by
    have hScale : (2 : ℝ) ^ A.card * ((2 : ℝ) ^ (B \ A).card / d) ≤
        (2 : ℝ) ^ A.card * 1 := by
      calc
        _ = (2 : ℝ) ^ B.card * (1 / d) := by
          rw [← Finset.card_sdiff_add_card_eq_card hAB, pow_add]
          ring
        _ ≤ _ := hCompare.trans (mul_le_mul_of_nonneg_left (mass_le_one A p b g hp hp1) hPow.le)
    have hDiv := (div_le_iff₀ hd).mp (le_of_mul_le_mul_left hScale hPow)
    rw [one_mul] at hDiv
    dsimp only [d] at hDiv
    exact_mod_cast hDiv
  refine ⟨A, g, hAB, hMax', hDeleted, hMass, ?_⟩
  intro i hi
  rw [mass_containing_eq A p b g hi]
  have hLocal := hMax' (A.erase i) ((Finset.erase_subset _ _).trans hAB) (g / b i)
  have hScale : mass (A.erase i) p b (g / b i) ≤ 2 * mass A p b g := by
    have hPowErase : 0 < (2 : ℝ) ^ (A.erase i).card := by positivity
    apply le_of_mul_le_mul_left _ hPowErase
    calc
      _ ≤ (2 : ℝ) ^ A.card * mass A p b g := hLocal
      _ = _ := by rw [← Finset.card_erase_add_one hi, pow_succ, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hScale hp).trans_eq (by ring)

end BPSW.OldBernoulliClass

#check @BPSW.OldBernoulliClass.mass_containing_eq
#check @BPSW.OldBernoulliClass.sum_mass_eq_one
#check @BPSW.OldBernoulliClass.exists_maximal_mass_class
#print axioms BPSW.OldBernoulliClass.mass_containing_eq
#print axioms BPSW.OldBernoulliClass.sum_mass_eq_one
#print axioms BPSW.OldBernoulliClass.exists_maximal_mass_class
