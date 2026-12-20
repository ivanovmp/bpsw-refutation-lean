import BPSW.SievePoint

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.MasterCrt BPSW.SievePrimitive BPSW.SieveRaw BPSW.SieveMain
open BPSW.SieveActual BPSW.SieveGeometry

namespace BPSW.SieveQuota

variable {P d z K x E L n Y j : ℕ} [NeZero d] [NeZero P] {μ e t M B : ℝ}
    {C : Finset (U P)} {except : Packet → Prop} {Q : Finset ℕ}

noncomputable def share (d : ℕ) (B : ℝ) := (1/2:ℝ) / ((d:ℝ)^2 * B)

structure Bounds (P d z K x n Y : ℕ) (B e t M : ℝ) : Prop where
  size : M * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤ share d B * (1/16) / (4 * factor z)
  err : t ≤ (1/16) / (16 * factor z)
  ratio : (K:ℝ)/x ≤ 1 / (16 * factor z)
  cap : ((↑(z^441 : ℕ) : ℝ) + K) * (P * e) ≤ share d B * (1/16) / (8 * factor z)

theorem lower (h : Balanced C except) (hj : 0 < j) (hb : (j:ℝ) ≤ B) :
    share d B ≤ scale C d j := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  have hh : (Nat.totient (d^2):ℝ) * j ≤ (d:ℝ)^2 * B :=
    mul_le_mul (by exact_mod_cast Nat.totient_le (d^2)) hb (by positivity) (by positivity)
  have hc : (1/2:ℝ) * Nat.totient P ≤ C.card := by
    linarith [h.density,Nat.cast_nonneg (α := ℝ) (Nat.totient P)]
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/2)
    (by positivity) hh).trans ?_
  unfold scale
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem terms (hz : 1 < z) (hc : Balanced C except) (he : 0 ≤ e)
    (hm : 1/16 ≤ μ) (hl : 0 < L) (_hq : NeZero (modulus Q))
    (hi : ((L^2 * Nat.card {y : U (modulus Q) // y^E = 1} : ℕ):ℝ) ≤ B)
    (h : Bounds P d z K x n Y B e t M) :
    Terms P d z K x E L n Y Q C μ e t M := by
  letI : Nonempty {y : U (modulus Q) // y^E = 1} := ⟨1,one_pow _⟩
  have hj : 0 < L^2 * Nat.card {y : U (modulus Q) // y^E = 1} :=
    Nat.mul_pos (pow_pos hl _) Nat.card_pos
  have hf := factor_pos hz
  have hn := mul_le_mul (lower (d := d) hc hj hi) hm (by norm_num)
    (by unfold scale; positivity)
  refine ⟨h.size.trans (div_le_div_of_nonneg_right hn (by positivity)),?_,?_⟩
  · have hh : 0 ≤ μ := by linarith
    have ht := h.err.trans (div_le_div_of_nonneg_right hm (by positivity))
    exact (add_le_add ht (mul_le_mul_of_nonneg_left h.ratio hh)).trans_eq (by ring)
  · have hcard : (C.card:ℝ) ≤ P := by
      exact_mod_cast (Finset.card_le_univ C).trans
        ((ZMod.card_units_eq_totient P).le.trans (Nat.totient_le P))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard he)
      (by positivity)).trans (h.cap.trans (div_le_div_of_nonneg_right hn (by positivity)))

end BPSW.SieveQuota

#check @BPSW.SieveQuota.lower
#check @BPSW.SieveQuota.terms
#print axioms BPSW.SieveQuota.lower
#print axioms BPSW.SieveQuota.terms
