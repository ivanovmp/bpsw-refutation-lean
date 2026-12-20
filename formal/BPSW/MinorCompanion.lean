import BPSW.MinorFrame
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option Elab.async false

namespace BPSW.MinorCompanion

open MinorLine (Vec det)

/-- The affine coordinate of an integral vector at an angle parameter. -/
noncomputable def tau (z : Vec) (r : ℝ) := (z.1:ℝ)+r*z.2

/-- Normalize a determinant-one companion at the endpoint where the affine
coordinate of the original vector is largest. -/
theorem exists_companion (z : Vec) (hz : MinorFrame.primitive z) :
    ∃ w : Vec, det z w = 1 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 1/2 ≤ tau z r →
      -2*tau z r ≤ tau w r ∧ tau w r ≤ 3*tau z r := by
  have hc : IsCoprime z.1 z.2 := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    exact hz
  obtain ⟨u, v, huv⟩ := hc
  let w₀ : Vec := (-v, u)
  have hw₀ : det z w₀ = 1 := by
    dsimp only [det, w₀]
    linear_combination huv
  let e : ℤ := if 0 ≤ z.2 then 1 else 0
  let k : ℤ := z.1+e*z.2
  have hk_eq : (k:ℝ) = tau z (e:ℝ) := by
    simp only [k, tau, Int.cast_add, Int.cast_mul]
  have heBounds : 0 ≤ (e:ℝ) ∧ (e:ℝ) ≤ 1 := by
    dsimp only [e]
    split_ifs <;> norm_num
  have hmax (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : tau z r ≤ (k:ℝ) := by
    rw [hk_eq]
    apply sub_nonneg.mp
    have he : tau z (e:ℝ)-tau z r = ((e:ℝ)-r)*z.2 := by
      unfold tau
      ring
    rw [he]
    by_cases hs : 0 ≤ z.2
    · have hr : r ≤ (e:ℝ) := by simpa [e, hs] using hr₁
      exact mul_nonneg (sub_nonneg.mpr hr) (by exact_mod_cast hs)
    · have hr : (e:ℝ) ≤ r := by simpa [e, hs] using hr₀
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr)
        (by exact_mod_cast (le_of_not_ge hs))
  by_cases hk : 0 < k
  · let l : ℤ := w₀.1+e*w₀.2
    let q : ℤ := l/k
    let w : Vec := (w₀.1-q*z.1, w₀.2-q*z.2)
    have hw : det z w = 1 := by
      unfold det at hw₀
      dsimp only [det, w]
      linear_combination hw₀
    have hw_rem : w.1+e*w.2 = l%k := by
      calc
        _ = l-k*q := by dsimp only [w, l, k]; ring
        _ = _ := by
          dsimp only [q]
          linear_combination -(Int.emod_add_ediv_mul l k)
    have hw_e : tau w (e:ℝ) = (↑(l%k:ℤ):ℝ) := by
      unfold tau
      exact_mod_cast hw_rem
    have hw_nonneg : 0 ≤ tau w (e:ℝ) := by
      rw [hw_e]
      exact_mod_cast (Int.emod_nonneg l hk.ne')
    have hw_le : tau w (e:ℝ) ≤ (k:ℝ) := by
      rw [hw_e]
      exact_mod_cast (Int.emod_lt_of_pos l hk).le
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have hw' : (z.1:ℝ)*w.2-(z.2:ℝ)*w.1 = 1 := by
      unfold det at hw
      exact_mod_cast hw
    refine ⟨w, hw, ?_⟩
    intro r hr₀ hr₁ hs
    have hid : (k:ℝ)*tau w r - tau z r*tau w (e:ℝ) = r-e := by
      rw [hk_eq]
      unfold tau
      linear_combination (r-(e:ℝ))*hw'
    have hs₀ : 0 ≤ tau z r := by linarith only [hs]
    have hlow := mul_nonneg hs₀ hw_nonneg
    have hupp := mul_le_mul_of_nonneg_left hw_le hs₀
    have hprod : 1 ≤ (k:ℝ)*(2*tau z r) := by
      calc
        1 ≤ 2*tau z r := by linarith only [hs]
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁
            (by linarith only [hs] : 0 ≤ 2*tau z r)
    refine ⟨(mul_le_mul_iff_left₀ hk').mp ?_, (mul_le_mul_iff_left₀ hk').mp ?_⟩
    · linarith only [hid, hlow, hprod, hr₀, heBounds.2]
    · linarith only [hid, hupp, hprod, hr₁, heBounds.1]
  · refine ⟨w₀, hw₀, ?_⟩
    intro r hr₀ hr₁ hs
    have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hk)
    linarith only [hs, hmax r hr₀ hr₁, hk']

end BPSW.MinorCompanion

#check @BPSW.MinorCompanion.exists_companion
#print axioms BPSW.MinorCompanion.exists_companion
