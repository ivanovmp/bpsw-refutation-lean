import BPSW.JointGrid

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.JointAmp

/-- Locate the half exponent of the cutoff on the joint grid. -/
theorem place {s d r : ℕ} (o : JointBase.Base s d r) (m : ℕ) :
    5000*step s m ≤ bits s m/(2*d) ∧ Z s d m = 2^(2*(bits s m/(2*d))) := by
  have hd : 0 < d := by have := o.big; omega
  have hr : 5000 ≤ r+10 := by have := o.large; have := o.hP; omega
  have hs : 5000*(2*d) ≤ 8*s := by
    calc
      _ = (2*d)*5000 := mul_comm _ _
      _ ≤ (2*d)*(r+10) := Nat.mul_le_mul_left _ hr
      _ ≤ s := o.margin
      _ ≤ _ := by omega
  have hexact := (lengths o.toParameters m).2.1
  refine ⟨?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*d), (powers s m).1]
    calc
      _ = (5000*(2*d))*step s m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  · have hdiv : bits s m/d = 2*(bits s m/(2*d)) := by
      apply Nat.div_eq_of_eq_mul_left hd
      calc
        _ = (bits s m/(2*d))*(2*d) := hexact.symm
        _ = _ := by ring
    rw [Z, hdiv]

/-- The actual sample amplitude and its normalized thinning bound on the joint scale. -/
theorem eventual {s d r : ℕ} (o : JointBase.Base s d r) (R : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {M : ℕ} (x : NumberOuter.Numbers s d r m),
      NumberScalars.Shape (JointGrid.F o) R M (JointGrid.freq o m) (JointGrid.k o m/50)
        (2^JointGrid.Pbit o m) x →
        (x.a*(2*x.G+1) ≤ (W s m : ℝ)^804 ∧
          x.a*(2*x.G+1)/(Z s d m : ℝ) ≤ 1/(2 : ℝ)^(bits s m/(2*d))) := by
  have hr : 1000 ≤ r := by have := o.large; have := o.hP; omega
  have hD : 0 < width d := by unfold width; omega
  have hF := (JointGrid.positive o).2.1
  filter_upwards [NumberSample.growth o.toParameters hF R, eventually_ge_atTop 1] with m hg hm
  obtain ⟨hlo, hhi, hD', hpay, _⟩ := hg
  obtain ⟨hw, hbit, _, _⟩ := initial o.toParameters hm
  have hw₂ : 2 ≤ W s m := by omega
  have hw₂' : (2 : ℝ) ≤ W s m := by exact_mod_cast hw₂
  have hw₀ : (0 : ℝ) ≤ W s m := Nat.cast_nonneg _
  have hau := (NumberSample.compares hw₂ hD hr hlo hhi hD').2.1
  intro M x hshape
  have ha : x.a ≤ (W s m : ℝ)^802 := by
    rw [hshape.a]
    exact_mod_cast hau
  have hpay' : 10*x.G*(2*(bits s m : ℝ))^4 ≤ W s m := by
    rw [hshape.G]
    exact hpay
  have hbit' : (1 : ℝ) ≤ bits s m := by exact_mod_cast (show 1 ≤ bits s m by omega)
  have hlo' : 1 ≤ (2*(bits s m : ℝ))^4 := one_le_pow₀ (by linarith)
  have hG : 10*x.G ≤ W s m := by
    have hh := mul_le_mul_of_nonneg_left hlo'
      (show 0 ≤ (10 : ℝ)*x.G from mul_nonneg (by norm_num) x.hG.le)
    linarith only [hh, hpay']
  have hG' : 2*x.G+1 ≤ (W s m : ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right hw₂' hw₀
    rw [← pow_two] at hh
    linarith only [hh, hG, hw₂', x.hG.le]
  have hAmp : x.a*(2*x.G+1) ≤ (W s m : ℝ)^804 := by
    calc
      _ ≤ (W s m : ℝ)^802*(W s m : ℝ)^2 :=
        mul_le_mul ha hG' (by linarith only [x.hG.le]) (by positivity)
      _ = _ := by rw [← pow_add]
  obtain ⟨hp, hZ⟩ := place o m
  let e := bits s m/(2*d)
  have hsmall : (W s m : ℝ)^804 ≤ (2 : ℝ)^e := by
    rw [W, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    calc
      _ ≤ step s m*5000 := Nat.mul_le_mul_left _ (by decide)
      _ = 5000*step s m := mul_comm _ _
      _ ≤ _ := hp
  have hZ' : (Z s d m : ℝ) = ((2 : ℝ)^e)^2 := by
    rw [hZ, Nat.cast_pow, Nat.cast_ofNat, show 2*(bits s m/(2*d)) = e*2 by dsimp [e]; ring,
      pow_mul]
  refine ⟨hAmp, ?_⟩
  change x.a*(2*x.G+1)/(Z s d m : ℝ) ≤ 1/(2 : ℝ)^e
  rw [hZ']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (2 : ℝ)^e*(2 : ℝ)^e := mul_le_mul_of_nonneg_right (hAmp.trans hsmall) (by positivity)
    _ = _ := by ring

end BPSW.JointAmp

#check @BPSW.JointAmp.place
#check @BPSW.JointAmp.eventual
#print axioms BPSW.JointAmp.place
#print axioms BPSW.JointAmp.eventual
