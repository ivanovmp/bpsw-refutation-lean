import BPSW.SieveMixBuild

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.HitTorsion BPSW.SieveMixFee

namespace BPSW.NumberMix

private noncomputable def lowWidth (J Y B u j : ℕ) : ℝ :=
  32*(J : ℝ)*Y*(j : ℝ)^B*32^u/(j : ℝ)^u

private theorem top_threshold {Y B J s : ℕ} (hJ : 0 < J)
    (h : 800*J*Y^6*32^s ≤ J^s) : threshold Y B J s J ≤ 2 := by
  have h' : (800 : ℝ)*J*(Y : ℝ)^6*32^s ≤ (J : ℝ)^s := by exact_mod_cast h
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  calc
    _ = 1 + (800*(J : ℝ)*(Y : ℝ)^6*32^s)/(J : ℝ)^s := by
      simp only [threshold, MixBucket.cap, lt_irrefl, if_false, Nat.cast_pow]
      ring
    _ ≤ 1 + 1 := add_le_add le_rfl ((div_le_iff₀ (pow_pos hJ' _)).mpr (by simpa using h'))
    _ = 2 := by norm_num

private theorem low_threshold {Y B J u j : ℕ} (h32 : 32 ≤ j) (hj : j < J) :
    threshold Y B J (2*u+1) j ≤ 1 + (lowWidth J Y B u j)^2 := by
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hj₃₂ : (32 : ℝ) ≤ j := by exact_mod_cast h32
  have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  let v : ℝ := (Y : ℝ)*(j : ℝ)^B*(32 : ℝ)^u/(j : ℝ)^u
  have hpow (x : ℝ) : x^(2*u+1) = (x^u)^2*x := by
    rw [pow_add, mul_comm 2 u, pow_mul, pow_one]
  have hfactor : (800 : ℝ)*J*(32/(j : ℝ)) ≤ (32*(J : ℝ))^2 := by
    have hdiv : (32 : ℝ)/(j : ℝ) ≤ 1 := (div_le_iff₀ hj₀).mpr (by simpa using hj₃₂)
    calc
      _ ≤ (800 : ℝ)*J*1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ _ := by
        have hsq := mul_le_mul_of_nonneg_right hJ₁ (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
        nlinarith only [hsq, (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  calc
    _ = 1 + (800*(J : ℝ)*(32/(j : ℝ)))*v^2 := by
      simp only [threshold, MixBucket.cap, if_pos hj, Nat.cast_pow, hpow]
      dsimp [v]
      field_simp [hj₀.ne']
      ring
    _ ≤ 1 + (32*(J : ℝ))^2*v^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _))
    _ = _ := by
      dsimp [v, lowWidth]
      ring

private theorem low_term {m Y B J u a τ j : ℕ} {A : ℝ}
    (hm : 0 < m) (hmj : m ≤ j) (hu : B+τ+a ≤ u) (hA : 0 ≤ A) :
    (A*(j : ℝ)^τ) * lowWidth J Y B u j ≤ 32*(J : ℝ)*Y*A*32^u/(m : ℝ)^a := by
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr (hm.trans_le hmj)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hratio : (j : ℝ)^(B+τ)/(j : ℝ)^u ≤ 1/(m : ℝ)^a := by
    apply (div_le_div_iff₀ (pow_pos hj₀ _) (pow_pos hm₀ _)).mpr
    rw [one_mul]
    calc
      _ ≤ (j : ℝ)^(B+τ)*(j : ℝ)^a :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmj) _)
          (by positivity)
      _ = (j : ℝ)^(B+τ+a) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hj₁ hu
  calc
    _ = (32*(J : ℝ)*Y*A*32^u) * ((j : ℝ)^(B+τ)/(j : ℝ)^u) := by
      rw [pow_add]
      unfold lowWidth
      ring
    _ ≤ (32*(J : ℝ)*Y*A*32^u) * (1/(m : ℝ)^a) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

/-- Separate the common cost from the decaying cost, including the full last bucket. -/
theorem bound {V : ℕ} (C : Control V) {d K L H m J s Y B z n u a τ : ℕ}
    {A_H A_L R₀ : ℝ} (hm : 32 ≤ m) (hJ : m < J) (hs : s = 2*u+1) (hu : B+τ+a ≤ u)
    (hAH : 0 ≤ A_H) (hAL : 0 ≤ A_L) (hR : 0 ≤ R₀)
    (hP : SieveMixBuild.pairs Y B z n + 2 ≤ R₀^2)
    (hTop : 800*J*Y^6*32^s ≤ J^s)
    (hHigh : ∀ j ∈ Finset.Ioc m J, (amount C d K L H J j : ℝ) ≤ A_H)
    (hLow : ∀ j ∈ Finset.Ioc m J, j < J →
      (amount C d K L H J j : ℝ) ≤ A_L*(j : ℝ)^τ) :
    SieveMixBuild.price C d K L H m J s Y B z n ≤
      (J : ℝ)*A_H*R₀ + 32*(J : ℝ)^2*Y*A_L*32^u/(m : ℝ)^a := by
  let extra : ℝ := 32*(J : ℝ)*Y*A_L*32^u/(m : ℝ)^a
  have hExtra : 0 ≤ extra := by dsimp [extra]; positivity
  have hm₀ : 0 < m := by omega
  have hJ₀ : 0 < J := hm₀.trans hJ
  have hpoint (j : ℕ) (hj : j ∈ Finset.Ioc m J) :
      (amount C d K L H J j : ℝ) *
        Real.sqrt (SieveMixBuild.pairs Y B z n + threshold Y B J s j) ≤ A_H*R₀+extra := by
    obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp hj
    by_cases hfull : j = J
    · subst j
      have hsqrt : Real.sqrt (SieveMixBuild.pairs Y B z n + threshold Y B J s J) ≤ R₀ :=
        (Real.sqrt_le_sqrt ((add_le_add le_rfl (top_threshold hJ₀ hTop)).trans hP)).trans_eq
          (Real.sqrt_sq hR)
      exact (mul_le_mul (hHigh J hj) hsqrt (Real.sqrt_nonneg _) hAH).trans
        (le_add_of_nonneg_right hExtra)
    · have hlt : j < J := lt_of_le_of_ne hh hfull
      have hw : 0 ≤ lowWidth J Y B u j := by unfold lowWidth; positivity
      have hth : threshold Y B J s j ≤ 1 + (lowWidth J Y B u j)^2 := by
        rw [hs]
        exact low_threshold (hm.trans hl.le) hlt
      have hsqrt :
          Real.sqrt (SieveMixBuild.pairs Y B z n + threshold Y B J s j) ≤
            R₀ + lowWidth J Y B u j := by
        refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (add_nonneg hR hw))
        nlinarith only [hP, hth, mul_nonneg hR hw]
      calc
        _ ≤ (amount C d K L H J j : ℝ) * (R₀ + lowWidth J Y B u j) :=
          mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _)
        _ = (amount C d K L H J j : ℝ)*R₀ +
            (amount C d K L H J j : ℝ)*lowWidth J Y B u j := mul_add _ _ _
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hHigh j hj) hR)
          ((mul_le_mul_of_nonneg_right (hLow j hj hlt) hw).trans (low_term hm₀ hl.le hu hAL))
  unfold SieveMixBuild.price
  calc
    _ ≤ ∑ _j ∈ Finset.Ioc m J, (A_H*R₀+extra) := Finset.sum_le_sum hpoint
    _ = ((Finset.Ioc m J).card : ℝ) * (A_H*R₀+extra) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) * (A_H*R₀+extra) := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (mul_nonneg hAH hR) hExtra)
      exact Nat.cast_le.mpr (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
    _ = _ := by
      dsimp [extra]
      ring

end BPSW.NumberMix

#check @BPSW.NumberMix.bound
#print axioms BPSW.NumberMix.bound
