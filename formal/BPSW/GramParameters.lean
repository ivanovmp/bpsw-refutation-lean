import BPSW.ArcTask
import BPSW.SieveDyadic

set_option Elab.async false
set_option maxHeartbeats 850000

open Filter

namespace BPSW.GramParameters

private theorem period (D : ℕ) (hD : 0 < D) :
    ∀ᶠ b : ℕ in atTop, ArcTask.period b ≤ 2^(b/D) := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp (SieveDyadic.dominates (↑(200*D:ℕ):ℝ) 1)
  filter_upwards [eventually_ge_atTop (max 1 t * D)] with b hb
  let w := b/D
  have hw : max 1 t ≤ w := (Nat.le_div_iff_mul_le hD).mpr hb
  have hw₁ : 1 ≤ w := (le_max_left _ _).trans hw
  have htw : t ≤ w := (le_max_right _ _).trans hw
  have hr := Nat.mod_lt b hD
  have he : b%D + D*w = b := Nat.mod_add_div b D
  have hbw : b+1 ≤ D*(w+1) := by
    rw [mul_add, mul_one]
    omega
  have hcap : (200*D)*w ≤ (2:ℕ)^w := by
    have hc := ht w htw
    rw [pow_one] at hc
    exact_mod_cast hc
  change ArcTask.period b ≤ (2:ℕ)^w
  calc
    _ ≤ 100*(D*(w+1)) := Nat.mul_le_mul_left _ hbw
    _ ≤ 100*(D*(2*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = (200*D)*w := by ring
    _ ≤ _ := hcap

private theorem degree : ∀ᶠ b : ℕ in atTop, 2*ArcTask.degree b ≤ 2^(2*b) := by
  filter_upwards [eventually_ge_atTop (1:ℕ), SieveDyadic.dominates 400 289] with b hb hcb
  have hcb' : 400*b^289 ≤ (2:ℕ)^b := by exact_mod_cast hcb
  have hcap : 200*(b+1)*b^288 ≤ 400*b^289 := calc
    _ ≤ 200*(2*b)*b^288 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show b+1 ≤ 2*b by omega))
    _ = _ := by rw [pow_succ b 288]; ring
  calc
    2*ArcTask.degree b = (200*(b+1)*b^288)*2^b := by
      unfold ArcTask.degree ArcTask.period
      ring
    _ ≤ (400*b^289)*2^b := Nat.mul_le_mul_right _ hcap
    _ ≤ 2^b*2^b := Nat.mul_le_mul_right _ hcb'
    _ = 2^(2*b) := by rw [← pow_add, two_mul]

theorem eventual {d : ℕ} (hd : 8 ≤ d) :
    ∀ᶠ b : ℕ in atTop,
      let j := 3*d
      let P := ArcTask.period b
      let Q : ℕ := 2^(b/(32*j*d))
      64 ≤ Q ∧ P ≤ Q ∧ 2*j.factorial ≤ Q ∧ 4^(2*2^j) ≤ Q ∧
        2*ArcTask.degree b ≤ 2^(2*b) ∧
        ∀ V : ℕ, 2^(b/d) ≤ V → Q^(32*j) ≤ V ∧ 2^(2*b) ≤ V^j := by
  let j := 3*d
  let D := 32*j*d
  let M := 6 + 2*j.factorial + 2*(2*2^j)
  have hd₀ : 0 < d := by omega
  have hD : 0 < D := by dsimp [D, j]; positivity
  filter_upwards [period D hD, degree, eventually_ge_atTop (M*D), eventually_ge_atTop (2*d)]
    with b hbP hbdeg hbM hbD
  let w := b/D
  let Q : ℕ := 2^w
  change 64 ≤ Q ∧ ArcTask.period b ≤ Q ∧ 2*j.factorial ≤ Q ∧ 4^(2*2^j) ≤ Q ∧
    2*ArcTask.degree b ≤ 2^(2*b) ∧
    ∀ V : ℕ, 2^(b/d) ≤ V → Q^(32*j) ≤ V ∧ 2^(2*b) ≤ V^j
  have hw : M ≤ w := (Nat.le_div_iff_mul_le hD).mpr hbM
  have h64 : 64 ≤ Q := by
    change (2:ℕ)^6 ≤ 2^w
    exact Nat.pow_le_pow_right (by decide) (by unfold M at hw; omega)
  have hf : 2*j.factorial ≤ Q :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold M at hw; omega))
  have h4 : 4^(2*2^j) ≤ Q := calc
    _ = (2:ℕ)^(2*(2*2^j)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold M at hw; omega)
  refine ⟨h64, hbP, hf, h4, hbdeg, ?_⟩
  intro V hV
  have hleft : w*(32*j) ≤ b/d := by
    apply (Nat.le_div_iff_mul_le hd₀).mpr
    rw [mul_assoc]
    exact Nat.div_mul_le_self b D
  have hq : 2 ≤ b/d := (Nat.le_div_iff_mul_le hd₀).mpr hbD
  have hblock : b < (b/d+1)*d := (Nat.div_lt_iff_lt_mul hd₀).mp (Nat.lt_succ_self _)
  have hright : 2*b ≤ (b/d)*j := calc
    _ ≤ 2*((b/d+1)*d) := Nat.mul_le_mul_left _ hblock.le
    _ = (2*(b/d+1))*d := by ring
    _ ≤ (3*(b/d))*d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by dsimp [j]; ring
  constructor
  · calc
      Q^(32*j) = (2:ℕ)^(w*(32*j)) := (pow_mul _ _ _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by decide) hleft).trans hV
  · calc
      (2:ℕ)^(2*b) ≤ 2^((b/d)*j) := Nat.pow_le_pow_right (by decide) hright
      _ = ((2:ℕ)^(b/d))^j := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hV _

end BPSW.GramParameters

#check @BPSW.GramParameters.eventual
#print axioms BPSW.GramParameters.eventual