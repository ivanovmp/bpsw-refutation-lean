import BPSW.BoxClosure

set_option Elab.async false
set_option maxHeartbeats 600000

namespace BPSW.NumberFee

/-- The arithmetic budget for the three fees in the old-pool construction. -/
theorem bound {ℓ x W D D₀ Z J n N : ℕ} {P Γ ε δ : ℝ}
    (hℓ : 0 < ℓ) (hx : 1 ≤ x) (hW : 1 < W) (hWZ : W ≤ Z)
    (hδ : 0 < δ) (hε : 0 < ε) (hP : 0 < P) (_hΓ : 1 ≤ Γ) (hD₀ : 0 < D₀)
    (hlog : 1 + Real.log (↑(x+1 : ℕ) : ℝ) ≤ 2*(ℓ : ℝ))
    (hfee : PrimeCharge.fee (x+1) W ≤ P*x/ℓ)
    (hband : 1 + (ℓ : ℝ)*(3528 / Real.log Z) ≤ Γ)
    (hDfee : 2*P/(D₀ : ℝ) ≤ δ/8) (hcut : P*(2 : ℝ)^D*ε*Γ^D ≤ δ/8)
    (hpack : (J : ℝ)*(n*N : ℕ) ≤ δ/8*x/ℓ)
    (hroom : 128*(ℓ : ℝ)^2 ≤ δ*W) :
    CleanSupply.feeAll (x+1) D₀ Z W W + CutoffCarrier.feeAll (x+1) D Z ℓ W ε +
      (J : ℝ)*(n*N : ℕ) ≤ δ*x/ℓ := by
  have hℓ₀ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hℓ₁ : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hx₀ : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hW₀ : (0 : ℝ) < W := Nat.cast_pos.mpr (by omega)
  have hD₀' : (0 : ℝ) < D₀ := Nat.cast_pos.mpr hD₀
  have hX : (↑(x+1 : ℕ) : ℝ) ≤ 2*(x : ℝ) := by
    push_cast
    linarith
  have hclean : 2 * (PrimeCharge.fee (x+1) W / (D₀ : ℝ)) ≤ δ/8*x/ℓ := by
    calc
      _ ≤ 2 * ((P*x/ℓ)/ (D₀ : ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hfee hD₀'.le) (by norm_num)
      _ = (2*P/(D₀ : ℝ))*((x : ℝ)/ℓ) := by ring
      _ ≤ (δ/8)*((x : ℝ)/ℓ) := mul_le_mul_of_nonneg_right hDfee (by positivity)
      _ = _ := by ring
  have hsquare : 4*(↑(x+1 : ℕ) : ℝ)/Z ≤ 8*(x : ℝ)/W := by
    calc
      _ ≤ 4*(↑(x+1 : ℕ) : ℝ)/W := div_le_div_of_nonneg_left
        (by positivity) hW₀ (Nat.cast_le.mpr hWZ)
      _ ≤ 4*(2*(x : ℝ))/W :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) hW₀.le
      _ = _ := by ring
  have hlow :
      2*(↑(x+1 : ℕ) : ℝ)*((1 + Real.log (↑(x+1 : ℕ) : ℝ))/W) ≤ 8*(x : ℝ)*ℓ/W := by
    calc
      _ ≤ 2*(↑(x+1 : ℕ) : ℝ)*((2*(ℓ : ℝ))/W) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hW₀.le) (by positivity)
      _ ≤ 2*(2*(x : ℝ))*((2*(ℓ : ℝ))/W) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) (by positivity)
      _ = _ := by ring
  have hrest :
      4*(↑(x+1 : ℕ) : ℝ)/Z +
        2*(↑(x+1 : ℕ) : ℝ)*((1 + Real.log (↑(x+1 : ℕ) : ℝ))/W) ≤ δ/8*x/ℓ := by
    have hwide : 128*(ℓ : ℝ)^2/W ≤ δ := (div_le_iff₀ hW₀).mpr hroom
    calc
      _ ≤ 8*(x : ℝ)/W + 8*(x : ℝ)*ℓ/W := add_le_add hsquare hlow
      _ ≤ 8*(x : ℝ)*ℓ/W + 8*(x : ℝ)*ℓ/W := by
        exact add_le_add
          (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hℓ₁) hW₀.le) le_rfl
      _ = (128*(ℓ : ℝ)^2/W)*((x : ℝ)/ℓ)/8 := by
        field_simp [hℓ₀.ne', hW₀.ne']
        ring
      _ ≤ δ*((x : ℝ)/ℓ)/8 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwide (by positivity)) (by norm_num)
      _ = _ := by ring
  have hcutoff : CutoffCarrier.feeAll (x+1) D Z ℓ W ε ≤ δ/8*x/ℓ := by
    have hZ₁ : (1 : ℝ) < Z := by exact_mod_cast (show 1 < Z by omega)
    have hband₀ : 0 ≤ 1 + (ℓ : ℝ)*(3528 / Real.log Z) := by
      have := Real.log_pos hZ₁
      positivity
    have hPF : 0 ≤ P*x/ℓ*(2 : ℝ)^D :=
      mul_nonneg (div_nonneg (mul_nonneg hP.le hx₀) hℓ₀.le) (by positivity)
    unfold CutoffCarrier.feeAll
    calc
      _ ≤ (P*x/ℓ*(2 : ℝ)^D) * (ε * (1 + (ℓ : ℝ)*(3528 / Real.log Z))^D) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfee (by positivity)) (by positivity)
      _ ≤ (P*x/ℓ*(2 : ℝ)^D) * (ε * Γ^D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hband₀ hband D) hε.le) hPF
      _ = (P*(2 : ℝ)^D*ε*Γ^D)*((x : ℝ)/ℓ) := by ring
      _ ≤ (δ/8)*((x : ℝ)/ℓ) := mul_le_mul_of_nonneg_right hcut (by positivity)
      _ = _ := by ring
  unfold CleanSupply.feeAll
  have htotal : 0 ≤ δ*x/ℓ := div_nonneg (mul_nonneg hδ.le hx₀) hℓ₀.le
  rw [show δ/8*x/ℓ = (δ*x/ℓ)/8 by ring] at hclean hrest hcutoff hpack
  linarith only [hclean, hrest, hcutoff, hpack, htotal]

/-- Choose the removal threshold and the small error independently of the menu. -/
theorem choose {δ P Γ : ℝ} (hδ : 0 < δ) (hP : 0 < P) (hΓ : 1 ≤ Γ) (D : ℕ) :
    ∃ (D₀ : ℕ) (ε : ℝ), 16 ≤ D₀ ∧ 0 < ε ∧
      2*P/(D₀ : ℝ) ≤ δ/8 ∧ P*(2 : ℝ)^D*ε*Γ^D ≤ δ/8 := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max 16 (16*P/δ))
  have hD₁ : (16 : ℝ) < D₀ := (le_max_left _ _).trans_lt hD₀
  have hD₂ : 16*P/δ < (D₀ : ℝ) := (le_max_right _ _).trans_lt hD₀
  have hDpos : 0 < (D₀ : ℝ) := by linarith
  let C := P*(2 : ℝ)^D*Γ^D
  have hC : 0 < C := by
    have hΓ₀ : 0 < Γ := by linarith
    dsimp [C]
    exact mul_pos (mul_pos hP (by positivity)) (pow_pos hΓ₀ _)
  let ε := δ/(8*C)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hfee : 2*P/(D₀ : ℝ) ≤ δ/8 := by
    apply (div_le_iff₀ hDpos).mpr
    have h := (div_le_iff₀ hδ).mp hD₂.le
    linarith
  refine ⟨D₀, ε, by exact_mod_cast hD₁.le, hε, hfee, ?_⟩
  calc
    _ = C * ε := by dsimp [C]; ring
    _ = δ/8 := by
      dsimp [ε]
      field_simp [hC.ne']
    _ ≤ _ := le_rfl

end BPSW.NumberFee

#check @BPSW.NumberFee.bound
#check @BPSW.NumberFee.choose
#print axioms BPSW.NumberFee.bound
#print axioms BPSW.NumberFee.choose
