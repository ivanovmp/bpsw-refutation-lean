import BPSW.MarkRatio
import BPSW.MarkColor
import BPSW.MarkHarmonic

set_option Elab.async false
set_option maxHeartbeats 650000

open BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkChoose

private theorem log_200 : Real.log 200 ≤ 8 := calc
  _ ≤ Real.log ((2:ℝ)^8) := Real.log_le_log (by norm_num) (by norm_num)
  _ = (8:ℝ) * Real.log 2 := by simpa only [Nat.cast_ofNat] using Real.log_pow (2:ℝ) 8
  _ ≤ 8 := by linarith only [MarkRatio.log_two_limits.2]

theorem choose {l u g : ℕ} (hl : 2 ≤ l) (hu : u = 2^g * l) (hg : 32 ≤ g) :
    ∃ c : ℕ, (c = 1 ∨ c = 5) ∧
      let S := MarkColor.part (2^l) (2^u) c
      S ⊆ MarkEuler.band (2^l) (2^u) ∧ (∀ p ∈ S, p % 6 = c) ∧
      (MarkModel.E S)^2 ≤ 200 / (2:ℝ)^g ∧
      1 ≤ MarkHarmonic.mass S ∧ MarkHarmonic.mass S ≤ (g:ℝ)+8 := by
  let x : ℕ := 2^l
  let y : ℕ := 2^u
  let R := MassClass.V y / MassClass.V x
  let G := (2 : ℝ)^g
  have hG : 0 < G := by dsimp [G]; positivity
  have hx : 4 ≤ x := calc
    4 = (2:ℕ)^2 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hl
  have hlu : l ≤ u := by
    rw [hu]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hxy : x ≤ y := Nat.pow_le_pow_right (by decide) hlu
  obtain ⟨c, hc, hS, hcolor, hR, hM, hE⟩ := MarkColor.choose hx hxy
  let S := MarkColor.part x y c
  change S ⊆ MarkEuler.band x y at hS
  have hp (p : ℕ) (h : p ∈ S) : 5 ≤ p := by
    have hpx := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS h)).1).1
    omega
  have hpos := (MarkHarmonic.positive hp).1
  obtain ⟨h₁, h₂⟩ := MarkHarmonic.bound hp
  obtain ⟨hlo, hhi⟩ := MarkRatio.bounds hl hu
  have hlo' : 1 / (200 * G) ≤ model S inv := hlo.trans hR
  have hhi' : (model S inv)^2 ≤ 200 / G := hM.trans hhi
  have hlogG : Real.log G = (g:ℝ) * Real.log 2 := by
    dsimp only [G]
    rw [Real.log_pow]
  have hg1 : (g:ℝ)/2 ≤ Real.log G := by
    rw [hlogG]
    have h := mul_le_mul_of_nonneg_left MarkRatio.log_two_limits.1 (Nat.cast_nonneg g)
    linarith only [h]
  have hg2 : Real.log G ≤ (g:ℝ) := by
    rw [hlogG]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2
  have hLower := Real.log_le_log (by positivity : 0 < 1 / (200 * G)) hlo'
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hG.ne'] at hLower
  have hUpper := Real.log_le_log (pow_pos hpos 2) hhi'
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_div (by norm_num) hG.ne'] at hUpper
  have hg' : (32:ℝ) ≤ g := by exact_mod_cast hg
  refine ⟨c, hc, hS, hcolor, hE.trans hhi, ?_, ?_⟩
  · change 1 ≤ MarkHarmonic.mass S
    linarith only [h₂, hUpper, hg1, hg', log_200]
  · change MarkHarmonic.mass S ≤ (g : ℝ) + 8
    linarith only [h₁, hLower, hg2, log_200]

end BPSW.MarkChoose

#check @BPSW.MarkChoose.choose
#print axioms BPSW.MarkChoose.choose
