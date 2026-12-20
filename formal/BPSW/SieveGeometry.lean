import BPSW.SieveFrame

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveLower BPSW.SieveScreen BPSW.SieveLoss
open BPSW.SieveTransition BPSW.SieveShape BPSW.SieveMain BPSW.SieveFrame
open BPSW.SieveMask BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveActual

namespace BPSW.SieveGeometry

variable {T Q : Finset ℕ} {P d z N X K x E L Y n : ℕ} {w : ℕ → ℝ}
    {C : Finset (U P)} {except : Packet → Prop} {e t M : ℝ}

structure Terms (P d z K x E L n Y : ℕ) (Q : Finset ℕ) (C : Finset (U P))
    (μ e t M : ℝ) : Prop where
  size : M * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤
    scale C d (L^2 * Nat.card {y : U (modulus Q) // y^E = 1}) * μ / (4 * factor z)
  err : t + μ * ((K:ℝ) / x) ≤ μ / (8 * factor z)
  cap : ((↑(z^441 : ℕ) : ℝ) + K) * (C.card * e) ≤
    scale C d (L^2 * Nat.card {y : U (modulus Q) // y^E = 1}) * μ / (8 * factor z)

theorem mono [NeZero P] [NeZero d] {i j : ℕ} (C : Finset (U P)) (h : i ≤ j) (hi : 0 < i) :
    scale C d j ≤ scale C d i := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

theorem geometry [NeZero P] [NeZero d] (A : ℕ)
    (h : Data T Q P d z w) (hc : Cancel C except)
    (hx : 0 < x) (hX : 1 ≤ X) (hlo : ∀ p ∈ Q, x ≤ p) (hhi : ∀ p ∈ Q, p ≤ X)
    (hK : Q.card ≤ K) (hn : (P*d^2) * X^K * max (z^441) X ≤ N)
    (hz : 1 < z) (hw : ∀ a ∈ T, 0 ≤ w a) (he : 0 ≤ e)
    (ht : Terms P d z K x E L n Y Q C (∑ a ∈ T, w a) e t M) :
    SieveSupply.Geometry T Q (P*d^2) d P z N C.card E A L n Y w (masked C w) except t e M := by
  refine ⟨frame h hX hhi hK hn,?_⟩
  intro b hb _ _ H _ hi u
  have hh := shape h hc hb H u A
  have hμ := Finset.sum_nonneg hw
  letI : NeZero (modulus Q) := ⟨(MasterLaw.squarefree h.primes).ne_zero⟩
  have hj : 0 < H.index := by rw [← SieveTarget.card H]; exact Fintype.card_pos
  have hf := factor_pos hz
  have hm := mul_le_mul_of_nonneg_right (mono (d := d) C hi hj) hμ
  refine ⟨_,hh,ht.size.trans (div_le_div_of_nonneg_right hm (by positivity)),?_⟩
  have h1 := mul_le_mul_of_nonneg_left ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (inv_le hx hlo hK) hμ)).trans ht.err) hh.pos
  have hcard := SieveFrame.count (primes d P z Q)
    (fun p hp => (Finset.mem_filter.mp hp).2.1) z
  have h2 := (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr hcard) (Nat.cast_le.mpr hK))
    (mul_nonneg (Nat.cast_nonneg C.card) he)).trans
      (ht.cap.trans (div_le_div_of_nonneg_right hm (by positivity)))
  exact (add_le_add h1 h2).trans_eq (by ring)

end BPSW.SieveGeometry

#check @BPSW.SieveGeometry.mono
#check @BPSW.SieveGeometry.geometry
#print axioms BPSW.SieveGeometry.mono
#print axioms BPSW.SieveGeometry.geometry
