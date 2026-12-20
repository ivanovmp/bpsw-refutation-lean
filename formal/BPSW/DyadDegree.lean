import BPSW.WideLate

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open Filter BPSW.WideLate

namespace BPSW.DyadDegree

theorem eventual {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ b : ℕ in atTop, 2^20 ≤ u D b ∧ (u D b)^20 ≤ start D b ∧
      ∀ j : ℕ, start D b ≤ j → ∀ t : ℝ, |t|+3 ≤ (2 : ℝ)^(2*b+3) →
        |t|^6 ≤ ((2 : ℝ)^j)^(u D b) := by
  let A := 1024*C D*(128*C D)^20
  have hC : 0 < C D := by unfold C; omega
  have hA : 1 ≤ A := by change 0 < A; unfold A; positivity
  filter_upwards [RareLimit.eventual A 41, WideLate.eventual hD,
    eventually_ge_atTop (2^1024 : ℕ)] with b hbRare hbLate hbLog
  obtain ⟨hb, _, _, _, _, _, _, hscale, _⟩ := hbLate
  have hlog : 1024 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by decide : 1 < 2) hbLog
  have hl : 1024 ≤ ell b := by unfold ell; omega
  have hl₀ : 0 < ell b := by omega
  have hlarge : 2^20 ≤ u D b := calc
    _ = (1024 : ℕ)^2 := by decide
    _ ≤ (ell b)^2 := Nat.pow_le_pow_left hl _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (show 0 < 128*C D by positivity)
  have hsize : (u D b)^20 ≤ start D b := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 1024*C D*ell b)).2
    calc
      _ = A*(ell b)^41 := by
        unfold u A
        rw [mul_pow, ← pow_mul]
        ring
      _ ≤ (A*ell b)^41 := by
        rw [mul_pow]
        apply Nat.mul_le_mul_right
        simpa only [pow_one] using Nat.pow_le_pow_right hA (by decide : 1 ≤ 41)
      _ ≤ b := by simpa only [ell, Nat.add_comm 1] using hbRare
  have hdegree : K D*ell b ≤ u D b := calc
    _ = (128*C D)*(1024*ell b) := by unfold K; ring
    _ ≤ (128*C D)*(ell b*ell b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
    _ = _ := by rw [u, pow_two]
  refine ⟨hlarge, hsize, ?_⟩
  intro j hj t ht
  have hexp : 18*b ≤ j*u D b := calc
    _ ≤ start D b*K D*ell b := hscale
    _ = start D b*(K D*ell b) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul hj hdegree
  calc
    _ ≤ ((2 : ℝ)^(2*b+3))^6 :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith only [ht]) _
    _ = (2 : ℝ)^((2*b+3)*6) := (pow_mul _ _ _).symm
    _ ≤ (2 : ℝ)^(18*b) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ (2 : ℝ)^(j*u D b) := pow_le_pow_right₀ (by norm_num) hexp
    _ = _ := pow_mul _ _ _

end BPSW.DyadDegree

#check @BPSW.DyadDegree.eventual
#print axioms BPSW.DyadDegree.eventual
