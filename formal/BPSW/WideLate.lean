import BPSW.TwistBudget
import BPSW.TwistPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open Filter

namespace BPSW.WideLate

def C (D : ℕ) := 3200000*D

def K (D : ℕ) := 2^17*C D

def ell (b : ℕ) := 1+Nat.log 2 b

def start (D b : ℕ) := b/(1024*C D*ell b)

def u (D b : ℕ) := 128*C D*(ell b)^2

theorem eventual {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ b : ℕ in atTop, 64 ≤ b ∧ 2 ≤ Real.log b ∧ Real.log b ≤ (ell b : ℝ) ∧
      start D b ≤ 5*b ∧ 2^12*b^2560 ≤ 2^(start D b) ∧ 6^200 ≤ 2^(start D b) ∧
      2^17*(K D)^7*(ell b)^7 ≤ start D b ∧ 18*b ≤ start D b*K D*ell b ∧
      4*TwistPrice.radius D b ≤ 1/4 := by
  let F := 1024*C D
  let G := 2^17*(K D)^7+2600
  let A := F*G
  have hF : 0 < F := by unfold F C; omega
  have hG : 2600 ≤ G := by unfold G; omega
  have hA : 1 ≤ A := Nat.mul_pos hF (by omega : 0 < G)
  filter_upwards [RareLimit.eventual A 8, TwistBudget.eventual D hD,
    eventually_ge_atTop (256 : ℕ)] with b hRare hBudget hb
  have hRare' : (A*ell b)^8 ≤ b := by simpa only [ell, Nat.add_comm 1] using hRare
  change 2 ≤ Real.log b ∧ (TwistPrice.radius D b)^2*(b : ℝ) ≤ 1 at hBudget
  obtain ⟨hlogB, hRadius⟩ := hBudget
  let l := ell b
  let J := F*l
  let m := start D b
  have hl : 1 ≤ l := by unfold l ell; omega
  have hJ : 0 < J := Nat.mul_pos hF hl
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h2l : b < (2 : ℕ)^l := by
    simpa only [l, ell, Nat.add_comm 1] using Nat.lt_pow_succ_log_self
      (by decide : 1 < (2 : ℕ)) b
  have hlogL : Real.log b ≤ (l : ℝ) := calc
    _ ≤ Real.log (↑(2^l : ℕ) : ℝ) := Real.log_le_log hb₀ (by exact_mod_cast h2l.le)
    _ = (l : ℝ)*Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) SieveDyadic.log_bounds.2
  have hAl : A*l^8 ≤ b := calc
    _ ≤ A^8*l^8 := Nat.mul_le_mul_right _ (by
      simpa only [pow_one] using Nat.pow_le_pow_right hA (by decide : 1 ≤ 8))
    _ = (A*l)^8 := (mul_pow _ _ _).symm
    _ ≤ _ := hRare'
  have hstart : G*l^7 ≤ m := (Nat.le_div_iff_mul_le hJ).2 (calc
    _ = A*l^8 := by dsimp only [J, A]; ring
    _ ≤ _ := hAl)
  have hstart₇ : 2^17*(K D)^7*l^7 ≤ m :=
    (Nat.mul_le_mul_right _ (show 2^17*(K D)^7 ≤ G by unfold G; omega)).trans hstart
  have hconst : 2600*l^7 ≤ m := (Nat.mul_le_mul_right _ hG).trans hstart
  have hl₇ : l ≤ l^7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hl (by decide : 1 ≤ 7)
  have hExp : 12+2560*l ≤ m := calc
    _ ≤ 2600*l := by omega
    _ ≤ 2600*l^7 := Nat.mul_le_mul_left _ hl₇
    _ ≤ _ := hconst
  have h600 : 600 ≤ m := by omega
  have htop : m ≤ 5*b := (Nat.div_le_self b J).trans (by omega)
  have hpow : 2^12*b^2560 ≤ 2^m := calc
    _ ≤ 2^12*(2^l)^2560 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2l.le _)
    _ = 2^(12+2560*l) := by rw [← pow_mul, ← pow_add, mul_comm l 2560]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp
  have hpow6 : 6^200 ≤ 2^m := calc
    _ ≤ ((2 : ℕ)^3)^200 := Nat.pow_le_pow_left (by decide) _
    _ = 2^600 := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h600
  have htimes : 18*b ≤ m*K D*l := by
    have hu : b < (m+1)*J := (Nat.div_lt_iff_lt_mul hJ).mp
      (show b/J < m+1 from Nat.lt_succ_self m)
    have hJ' : 36*J ≤ K D*l := calc
      _ = (36*1024)*C D*l := by dsimp only [J,F]; ring
      _ ≤ 2^17*C D*l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := rfl
    calc
      _ ≤ 18*((m+1)*J) := Nat.mul_le_mul_left _ hu.le
      _ ≤ 18*((2*m)*J) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = m*(36*J) := by ring
      _ ≤ m*(K D*l) := Nat.mul_le_mul_left _ hJ'
      _ = _ := by ring
  have hR₂ : (TwistPrice.radius D b)^2 * 256 ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (sq_nonneg _)).trans hRadius
  have hRest : 4*TwistPrice.radius D b ≤ 1/4 := by
    nlinarith only [hR₂, sq_nonneg (TwistPrice.radius D b-1/16)]
  exact ⟨by omega, hlogB, hlogL, htop, hpow, hpow6, hstart₇, htimes, hRest⟩

end BPSW.WideLate

#check @BPSW.WideLate.eventual
#print axioms BPSW.WideLate.eventual
