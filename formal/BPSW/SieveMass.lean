import BPSW.SieveProfile
import BPSW.SieveChebyshev
import BPSW.SievePoint

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveMean BPSW.SieveProfile BPSW.SievePhi

namespace BPSW.SieveMass

variable {u : ℝ} {Y₀ Y T m p : ℕ}

theorem lower (hu : 0 < u) (ht : Real.exp u = T)
    (hm : (m:ℝ) * Real.log 8 ≤ u/2) (hp : p ∈ Finset.Ioc T (8*T)) :
    1/2 ≤ shape u m p := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp hp
  have ht' : 0 < (T : ℝ) := ht ▸ Real.exp_pos u
  have hup : u ≤ Real.log p := by
    rw [← Real.exp_le_exp,Real.exp_log (by exact_mod_cast (show 0 < p by omega)),ht]
    exact_mod_cast hl.le
  have hhi : Real.log p ≤ Real.log 8 + u := by
    have hh' := Real.log_le_log (by exact_mod_cast (show 0 < p by omega) : (0:ℝ) < p)
      (by exact_mod_cast hh : (p:ℝ) ≤ 8*T)
    rwa [Real.log_mul (by norm_num) ht'.ne',← ht,Real.log_exp] at hh'
  have hv : 1 ≤ Real.log p / u := (one_le_div hu).mpr hup
  unfold shape phi
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le
    (le_mul_of_one_le_left (Real.exp_pos _).le hv) m)
  rw [← Real.exp_nat_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg m)]

theorem mass : ∃ T₀ : ℕ, ∀ {T Y₀ Y m : ℕ} {u : ℝ}, T₀ ≤ T → Y₀ ≤ T → 8*T ≤ Y →
    0 < u → Real.exp u = T → (m:ℝ) * Real.log 8 ≤ u/2 →
    1/16 ≤ ∑ p ∈ tags Y₀ Y, w (shape u m) p := by
  obtain ⟨T₀,hT⟩ := SieveChebyshev.block
  refine ⟨T₀,?_⟩
  intro T Y₀ Y m u h0 hl hh hu ht hm
  have hlog : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hsub : tags T (8*T) ⊆ tags Y₀ Y := by
    intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl.trans_lt hi,hj.trans hh⟩,hp⟩
  calc
    _ ≤ 1/2 * (Real.log 2 / 4) := by linarith
    _ ≤ 1/2 * ∑ p ∈ tags T (8*T), Real.log p / p :=
      mul_le_mul_of_nonneg_left (hT T h0) (by norm_num)
    _ ≤ ∑ p ∈ tags T (8*T), w (shape u m) p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hp
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (lower hu ht hm hi)
        (Real.log_nonneg (by exact_mod_cast hr.pos))) (Nat.cast_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ hp _ => (SievePoint.weight (fun n _ => good hu m n) hp).1

end BPSW.SieveMass

#check @BPSW.SieveMass.lower
#check @BPSW.SieveMass.mass
#print axioms BPSW.SieveMass.lower
#print axioms BPSW.SieveMass.mass
