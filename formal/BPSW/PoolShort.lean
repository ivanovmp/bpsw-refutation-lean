import BPSW.PoolSplit

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue
open BPSW.PoolSplit BPSW.PoolWeighted

namespace BPSW.PoolShort

variable {L T i : ℕ} {F : Finset ℕ} {b : Base}

structure Cover (b : Base) (L : ℕ) : Prop where
  fair : Fair b
  prime : Primes b.M
  pos : 0 < L
  low : ∀ r ∈ b.M, r ≤ L → fee b.p r = 1
  high : ∀ r ∈ b.M, L < r → fee b.p r / r ≤ 1/(L:ℝ)

theorem cover (h : Fair b) (hp : Primes b.M) (hl : 0 < L) (ht : L ≤ T)
    (hu : ∀ r ∈ b.M, b.p r = if r ≤ T then 1/2 else (T:ℝ)/r) : Cover b L := by
  refine ⟨h,hp,hl,?_,?_⟩
  · intro r hr he
    rw [fee,hu r hr,if_pos (he.trans ht)]
    norm_num
  · intro r hr he
    have hh := hp r hr
    rw [fee,hu r hr]
    split
    · rw [show ((1/2:ℝ)⁻¹ - 1) = 1 by norm_num]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he.le)
    · have ht' := hl.trans_le ht
      have hr' := hh.pos
      rw [inv_div]
      calc
        _ ≤ ((r:ℝ)/T)/r := div_le_div_of_nonneg_right
          (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)
        _ = 1/(T:ℝ) := by field_simp
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ht)

variable (s : Cover b L)
include s

theorem unit (hf : F ⊆ b.M) (hl : modulus F ≤ L) : rate b.p F = 1 := by
  refine Finset.prod_eq_one fun r hr => s.low r (hf hr) ?_
  have hp := PoolResidue.pos (F := F) (fun _ h => s.prime _ (hf h))
  exact (Nat.le_of_dvd hp (Finset.dvd_prod_of_mem id hr)).trans hl

theorem price (hf : F ⊆ b.M) (hl : L < modulus F) :
    rate b.p F / (modulus F:ℝ) ≤ 1/(L:ℝ) := by
  have hp := s.pos
  by_cases hh : ∀ r ∈ F, r ≤ L
  · have he : rate b.p F = 1 := Finset.prod_eq_one fun r hr => s.low r (hf hr) (hh r hr)
    rw [he]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl.le)
  push Not at hh
  obtain ⟨r,hr,he⟩ := hh
  let f (q : ℕ) := fee b.p q / q
  have hlo (q) (hq : q ∈ F) : 0 ≤ f q := by
    have h := nonneg b s.fair (F := {q}) (Finset.singleton_subset_iff.mpr (hf hq))
    simp only [rate,Finset.prod_singleton] at h
    exact div_nonneg h (Nat.cast_nonneg _)
  have hu (q) (hq : q ∈ F) : f q ≤ 1 := by
    by_cases h : q ≤ L
    · unfold f
      rw [s.low q (hf hq) h]
      exact div_le_one_of_le₀ (by exact_mod_cast (s.prime q (hf hq)).one_lt.le)
        (Nat.cast_nonneg _)
    exact (s.high q (hf hq) (lt_of_not_ge h)).trans
      (div_le_one_of_le₀ (by exact_mod_cast hp) (Nat.cast_nonneg _))
  have ha : rate b.p F / (modulus F:ℝ) = ∏ q ∈ F, f q := by
    simp [rate,modulus,f,Finset.prod_div_distrib]
  rw [ha,← Finset.mul_prod_erase F f hr]
  refine (mul_le_of_le_one_right (hlo r hr) ?_).trans (s.high r (hf hr) he)
  exact Finset.prod_le_one (fun _ h => hlo _ (Finset.mem_of_mem_erase h))
    (fun _ h => hu _ (Finset.mem_of_mem_erase h))

theorem long_bound (hi : i ∈ b.I) :
    tail b i L ≤ (2:ℝ)^(labels b i).card / L := by
  let S := (labels b i).powerset
  calc
    _ ≤ ∑ _F ∈ S.filter (fun F => ¬modulus F ≤ L), 1/(L:ℝ) := by
      refine Finset.sum_le_sum fun F hF => ?_
      obtain ⟨hl,hh⟩ := Finset.mem_filter.mp hF
      exact price s ((Finset.mem_powerset.mp hl).trans (small hi)) (lt_of_not_ge hh)
    _ ≤ ∑ _F ∈ S, 1/(L:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by simp [S,div_eq_mul_inv]

end BPSW.PoolShort

#check @BPSW.PoolShort.cover
#check @BPSW.PoolShort.unit
#check @BPSW.PoolShort.price
#check @BPSW.PoolShort.long_bound
#print axioms BPSW.PoolShort.cover
#print axioms BPSW.PoolShort.unit
#print axioms BPSW.PoolShort.price
#print axioms BPSW.PoolShort.long_bound
