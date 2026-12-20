import BPSW.ArcNodes
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.ArcModulus

theorem bounds {b y X Y Q G : ℕ} (hb : 32 ≤ b) (hy : y < b)
    (hX : X = 2^b) (hY : Y = 2^y) (hQ : Q = b^64) (hG : G = 2*X*Q.factorial)
    (ha : ∃ a ∈ Finset.Ico Y (2*Y), 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p) :
    Q.factorial ∣ G ∧ 2*Y < G ∧ 40960*b^214 ≤ Y ∧ 4*Q^2*Q < Y ∧ Y ∣ G := by
  obtain ⟨a, haY, ha₁, haP⟩ := ha
  have ha₂ := (Finset.mem_Ico.mp haY).2
  have hap := haP a.minFac (Nat.minFac_prime ha₁.ne') (Nat.minFac_dvd a)
  have hpa := Nat.le_of_dvd (show 0 < a by omega) (Nat.minFac_dvd a)
  have hband : b^224 < 2*Y := (hap.trans_le hpa).trans ha₂
  have hb₀ : 0 < b := by omega
  have hb₁₀ : 81920 ≤ b^10 := calc
    81920 ≤ (32:ℕ)^10 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_left hb 10
  have hpow : 2*(40960*b^214) ≤ b^224 := calc
    2*(40960*b^214) = b^214*81920 := by ring
    _ ≤ b^214*b^10 := Nat.mul_le_mul_left _ hb₁₀
    _ = _ := (pow_add b 214 10).symm
  have hlow : 40960*b^214 ≤ Y := by omega
  have hpow' : b^192 ≤ b^214 := Nat.pow_le_pow_right hb₀ (by decide)
  have hbpow : 0 < b^214 := pow_pos hb₀ _
  have hcut : 4*Q^2*Q < Y := calc
    _ = 4*b^192 := by rw [hQ]; ring
    _ ≤ 4*b^214 := Nat.mul_le_mul_left 4 hpow'
    _ < 40960*b^214 := Nat.mul_lt_mul_of_pos_right (by decide) hbpow
    _ ≤ _ := hlow
  have hXY : Y < X := by
    rw [hY, hX]
    exact Nat.pow_lt_pow_right (by decide) hy
  have hGlo : 2*X ≤ G := by
    rw [hG]
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hYG : 2*Y < G := (Nat.mul_lt_mul_of_pos_left hXY (by decide)).trans_le hGlo
  have hYX : Y ∣ X := by
    rw [hY, hX]
    exact pow_dvd_pow _ hy.le
  refine ⟨?_, hYG, hlow, hcut, hYX.trans ?_⟩
  · rw [hG]
    exact dvd_mul_left _ _
  · rw [hG, Nat.mul_assoc]
    exact (dvd_mul_right X Q.factorial).trans (dvd_mul_left _ _)

theorem offset {G Q Y : ℕ} [NeZero G] (hY : 0 < Y) {r : ℤ}
    (hr : r ∈ ArcNodes.offsets (ArcNodes.width G Q Y)) :
    |(Y:ℝ)*(r:ℝ)/(G:ℝ)| ≤ 2*(Q:ℝ) := by
  let R := ArcNodes.width G Q Y
  have hr' : -(R:ℤ) ≤ r ∧ r ≤ (R:ℤ) := Finset.mem_Icc.mp hr
  have hR : |(r:ℝ)| ≤ (R:ℝ) := abs_le.mpr
    ⟨by exact_mod_cast hr'.1, by exact_mod_cast hr'.2⟩
  have hwidth : (R:ℝ)*(Y:ℝ) ≤ 2*(G:ℝ)*(Q:ℝ) := by
    exact_mod_cast (show R*Y ≤ 2*G*Q from Nat.div_mul_le_self _ _)
  have hGR : (0:ℝ) < G := by exact_mod_cast NeZero.pos G
  have hYR : (0:ℝ) < Y := by exact_mod_cast hY
  rw [abs_div, abs_mul, abs_of_pos hYR, abs_of_pos hGR]
  apply (div_le_iff₀ hGR).mpr
  calc
    _ ≤ (Y:ℝ)*(R:ℝ) := mul_le_mul_of_nonneg_left hR hYR.le
    _ = (R:ℝ)*(Y:ℝ) := mul_comm _ _
    _ ≤ 2*(G:ℝ)*(Q:ℝ) := hwidth
    _ = _ := by ring

end BPSW.ArcModulus

#check @BPSW.ArcModulus.bounds
#check @BPSW.ArcModulus.offset
#print axioms BPSW.ArcModulus.bounds
#print axioms BPSW.ArcModulus.offset