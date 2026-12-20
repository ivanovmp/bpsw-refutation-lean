import BPSW.ShortSieve
import Mathlib.NumberTheory.Harmonic.Bounds

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortPair

namespace BPSW.PrimeModel

variable {z p : ℕ} {S : Finset ℕ}

noncomputable def inv (p : ℕ) := 1/(p:ℝ)

def free (z : ℕ) (S : Finset ℕ) :=
  (Finset.Icc 1 z).filter fun n => ∀ p ∈ S, ¬p ∣ n

noncomputable def mass (z : ℕ) (S : Finset ℕ) := ∑ n ∈ free z S, inv n

theorem removed (p : ℕ) :
    (∑ n ∈ (free z S).filter (fun n => p ∣ n), inv n) ≤ inv p * mass z S := by
  let V := (free z S).filter (fun n => p ∣ n)
  have he (n) (hn : n ∈ V) : p * (n/p) = n := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  have ha (n) (hn : n ∈ V) := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
  have hsub : V.image (fun n => n/p) ⊆ free z S := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (ha n hn).1
    have hh : 0 < n/p := by
      have h := he n hn
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,mul_zero] at h
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh,(Nat.div_le_self _ _).trans hu⟩,?_⟩
    intro q hq hd
    exact (ha n hn).2 q hq ((he n hn) ▸ dvd_mul_of_dvd_right hd p)
  have hinj : Set.InjOn (fun n => n/p) (V : Set ℕ) := by
    intro m hm n hn h
    exact (he m hm).symm.trans ((congrArg (p * ·) h).trans (he n hn))
  rw [mass,Finset.mul_sum]
  refine Eq.trans_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => by unfold inv; positivity)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold inv
  rw [div_mul_div_comm,one_mul,← Nat.cast_mul,he n hn]

theorem step (p : ℕ) :
    (1-inv p) * mass z S ≤ mass z (insert p S) := by
  have he : free z (insert p S) = (free z S).filter fun n => ¬p ∣ n := by
    ext n
    simp only [free,Finset.mem_filter,Finset.forall_mem_insert]
    tauto
  have hh := removed (z := z) (S := S) p
  have ha := Finset.sum_filter_add_sum_filter_not (free z S) (fun n => p ∣ n) inv
  unfold mass at hh ⊢
  rw [he]
  linarith only [hh,ha]

theorem lower (z : ℕ) (hs : Primes S) :
    Real.log ((z:ℝ)+1) * model S inv ≤ mass z S := by
  induction S using Finset.induction_on with
  | empty =>
    have h : free z ∅ = Finset.Icc 1 z := by ext; simp [free]
    rw [mass,h,model,Finset.prod_empty,mul_one]
    have he : (harmonic z:ℝ) = ∑ n ∈ Finset.Icc 1 z, inv n := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast,inv,one_div]
    rw [← he]
    simpa only [Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic z
  | @insert p S hp ih =>
    have h := hs p (Finset.mem_insert_self _ _)
    have hh : 0 ≤ 1 - inv p := sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast h.one_lt.le) (Nat.cast_nonneg _))
    rw [model,Finset.prod_insert hp,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (ih fun _ h => hs _ (Finset.mem_insert_of_mem h))
      hh).trans (step p)

end BPSW.PrimeModel

#check @BPSW.PrimeModel.removed
#check @BPSW.PrimeModel.step
#check @BPSW.PrimeModel.lower
#print axioms BPSW.PrimeModel.removed
#print axioms BPSW.PrimeModel.step
#print axioms BPSW.PrimeModel.lower
