import BPSW.PoolCarrier
import BPSW.PoolDyadic

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open ArithmeticFunction BPSW.PoolCarrier

namespace BPSW.PoolLarge

variable {X m Q : ℕ} {S : Finset ℕ} {C : ℝ}

theorem reciprocal (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hm : 0 < m) :
    (∑ r ∈ progression S m, 1/(r:ℝ)) ≤ (1+Real.log X)/m := by
  let f (r : ℕ) := (r-1)/m
  let I := progression S m
  have he (r) (hr : r ∈ I) : m * f r = r-1 :=
    Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2
  have hpos (r) (hr : r ∈ I) := hs r (Finset.mem_filter.mp hr).1
  have hf (r) (hr : r ∈ I) : 0 < f r := by
    have hh := he r hr
    have h := hpos r hr
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hh
    omega
  have hsub : I.image f ⊆ Finset.Icc 1 X := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨hf r hr,(Nat.div_le_self _ _).trans
      ((Nat.sub_le _ _).trans (hpos r hr).2)⟩
  have hinj : Set.InjOn f (I : Set ℕ) := by
    intro r hr s ht hh
    have hu := he r hr
    rw [hh,he s ht] at hu
    have := (hpos r hr).1
    have := (hpos s ht).1
    omega
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  calc
    _ ≤ ∑ t ∈ I.image f, (t:ℝ)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum fun r hr => ?_
      have ht := hf r hr
      have hh := (hpos r hr).1
      rw [one_div,inv_mul_eq_div,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
        one_mul]
      exact_mod_cast (he r hr).trans_le (Nat.sub_le r 1)
    _ ≤ ∑ t ∈ Finset.Icc 1 X, (t:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (harmonic X:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log X

theorem price_bound (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hq : 0 < Q)
    (hu : ∀ m ≤ Q, IsPrimePow m → (∑ r ∈ progression S m, 1/(r:ℝ)) ≤ C/m) :
    price X S ≤ 24*C^2 + 24*(1+Real.log X)^2/Q := by
  let f (m : ℕ) := vonMangoldt m * (∑ r ∈ progression S m, 1/(r:ℝ))^2
  have he : price X S = ∑ m ∈ Finset.Ioc 1 X, f m := by
    symm
    refine Finset.sum_subset (Finset.Ioc_subset_Icc_self) ?_
    intro m hm hn
    simp only [Finset.mem_Icc,Finset.mem_Ioc] at hm hn
    have hh : m = 1 := by omega
    simp [f,hh]
  have hb (m : ℕ) {c : ℝ} (h : IsPrimePow m →
      (∑ r ∈ progression S m, 1/(r:ℝ)) ≤ c/m) :
      f m ≤ vonMangoldt m / (m:ℝ)^2 * c^2 := by
    by_cases hm : IsPrimePow m
    · have hpos : 0 ≤ ∑ r ∈ progression S m, 1/(r:ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos (h hm) 2)
        (vonMangoldt_nonneg (n := m))).trans_eq (by ring)
    simp [f,vonMangoldt_eq_zero_iff.mpr hm]
  rw [he,← Finset.sum_filter_add_sum_filter_not _ (fun m => m ≤ Q)]
  apply add_le_add
  · have hh := PoolDyadic.tail (by decide : 0 < 1) X
    rw [Nat.cast_one,div_one] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (sq_nonneg C))
    rw [Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun m => m ≤ Q) (Finset.Ioc 1 X))
      (fun _ _ _ => mul_nonneg (div_nonneg vonMangoldt_nonneg (sq_nonneg _)) (sq_nonneg C)))
    exact Finset.sum_le_sum fun m hm => hb m (hu m (Finset.mem_filter.mp hm).2)
  · rw [mul_div_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (PoolDyadic.tail hq X) (sq_nonneg _))
    rw [Finset.sum_mul]
    have hsub : (Finset.Ioc 1 X).filter (fun m => ¬m ≤ Q) ⊆ Finset.Ioc Q X := by
      intro m hm
      obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge hr,(Finset.mem_Ioc.mp hl).2⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => mul_nonneg (div_nonneg vonMangoldt_nonneg (sq_nonneg _)) (sq_nonneg _)))
    exact Finset.sum_le_sum fun m hm => hb m (fun _ =>
      reciprocal hs (hq.trans (Finset.mem_Ioc.mp (hsub hm)).1))

end BPSW.PoolLarge

#check @BPSW.PoolLarge.reciprocal
#check @BPSW.PoolLarge.price_bound
#print axioms BPSW.PoolLarge.reciprocal
#print axioms BPSW.PoolLarge.price_bound
