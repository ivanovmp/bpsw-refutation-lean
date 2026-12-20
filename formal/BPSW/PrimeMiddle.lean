import BPSW.PrimeInput
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimeInput

namespace BPSW.PrimeMiddle

private theorem mem_mid {T Z r : ℕ} (ht : 3 ≤ T) :
    r ∈ mid T Z ↔ r.Prime ∧ T < r ∧ r ≤ Z := by
  rw [mid, Finset.mem_filter, mem_low]
  constructor
  · rintro ⟨⟨hp,_,hz⟩,hr⟩
    exact ⟨hp,hr,hz⟩
  · rintro ⟨hp,hr,hz⟩
    exact ⟨⟨hp,ht.trans hr.le,hz⟩,hr⟩

private theorem reciprocal {T : ℕ} (ht : 3 ≤ T) (J : ℕ) :
    (∑ r ∈ mid T (T^(2^J)), 1/(r : ℝ)) ≤ 12*(J : ℝ) := by
  induction J with
  | zero =>
    simp only [pow_zero, pow_one, Nat.cast_zero, mul_zero]
    have hEmpty : mid T T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨_,hl,hu⟩ := (mem_mid ht).mp hr
      omega
    rw [hEmpty, Finset.sum_empty]
  | succ J ih =>
    let y := T^(2^J)
    have hTy : T ≤ y := by
      calc
        T = T^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (show 0 < (2 : ℕ)^J by positivity)
    have hy3 : 3 ≤ y := ht.trans hTy
    have hySq : y ≤ y^2 := (pow_one y).symm.trans_le
      (Nat.pow_le_pow_right (by omega : 1 ≤ y) (by decide : 1 ≤ 2))
    have he : T^(2^(J+1)) = y^2 := by
      rw [pow_succ (2 : ℕ), pow_mul]
    have hSplit : mid T (y^2) = mid T y ∪ mid y (y^2) := by
      ext r
      simp only [Finset.mem_union, mem_mid ht, mem_mid hy3]
      by_cases hp : r.Prime
      · simp only [hp, true_and]
        omega
      · simp [hp]
    have hDisjoint : Disjoint (mid T y) (mid y (y^2)) := by
      apply Finset.disjoint_left.mpr
      intro r hr hs
      exact (not_lt_of_ge ((mem_mid ht).mp hr).2.2) ((mem_mid hy3).mp hs).2.1
    have hBlock := ShortHarmonic.bound (mid y (y^2)) y (by omega) (fun r hr => by
      obtain ⟨hp,hl,hu⟩ := (mem_mid hy3).mp hr
      exact ⟨hp,hl,hu.trans (Nat.pow_le_pow_left (Nat.le_succ y) 2)⟩)
    rw [he,hSplit,Finset.sum_union hDisjoint, Nat.cast_succ]
    exact (add_le_add ih hBlock).trans_eq (by ring)

theorem bound {T Z : ℕ} (ht : 3 ≤ T) (J : ℕ) (hz : Z ≤ T^(2^J)) :
    (∑ r ∈ PrimeInput.mid T Z, PrimeInput.prob T r) ≤ 12*(J : ℝ)*T := by
  have hSub : mid T Z ⊆ mid T (T^(2^J)) := fun r hr => by
    obtain ⟨hp,hl,hu⟩ := (mem_mid ht).mp hr
    exact (mem_mid ht).mpr ⟨hp,hl,hu.trans hz⟩
  have hSum : (∑ r ∈ mid T Z, 1/(r : ℝ)) ≤ 12*(J : ℝ) := by
    calc
      _ ≤ ∑ r ∈ mid T (T^(2^J)), 1/(r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ _ := reciprocal ht J
  calc
    _ = (T : ℝ) * ∑ r ∈ mid T Z, 1/(r : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr => by
        rw [prob, if_neg (not_le_of_gt ((mem_mid ht).mp hr).2.1), mul_one_div]
    _ ≤ (T : ℝ) * (12*(J : ℝ)) := mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _)
    _ = _ := by ring

theorem width {T Z i : ℕ} (ht : 3 ≤ T) (J : ℕ) (hi : i+1 ≤ T^(2^J)) :
    (PrimeInput.medium T Z i).card ≤ 2^J := by
  let F := medium T Z i
  have hSub : F ⊆ (i+1).primeFactors := fun r hr =>
    (Finset.mem_inter.mp (Finset.mem_inter.mp hr).2).1
  have hT : 1 < T := by omega
  apply (Nat.pow_le_pow_iff_right hT).mp
  calc
    T^F.card = ∏ _r ∈ F, T := (Finset.prod_const T).symm
    _ ≤ modulus F := Finset.prod_le_prod' fun r hr =>
      ((mem_mid ht).mp (Finset.mem_inter.mp hr).1).2.1.le
    _ ≤ i+1 := Nat.le_of_dvd (Nat.succ_pos i)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hSub).trans (Nat.prod_primeFactors_dvd _))
    _ ≤ _ := hi

end BPSW.PrimeMiddle

#check @BPSW.PrimeMiddle.bound
#check @BPSW.PrimeMiddle.width
#print axioms BPSW.PrimeMiddle.bound
#print axioms BPSW.PrimeMiddle.width
