import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

set_option Elab.async false

namespace BPSW.ArcGate

def t (a b M N : ℕ) : ℤ := (b:ℤ)*M - (a:ℤ)*N

def phase (a b M N : ℕ) : ℤ := t a b M N - b + a

theorem phase_lt {a b M N Y : ℕ}
    (ha : Y ≤ a ∧ a < 2*Y) (hb : Y ≤ b ∧ b < 2*Y)
    (ht : |t a b M N| ≤ (Y:ℤ)) :
    |phase a b M N| < 2*(Y:ℤ) := by
  rw [abs_le] at ht
  rw [abs_lt]
  unfold phase
  omega

private theorem phase_eq_zero_iff {a b M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    phase a b M N = 0 ↔ b*(M-1) = a*(N-1) := by
  have he : phase a b M N = (↑(b*(M-1):ℕ):ℤ) - (↑(a*(N-1):ℕ):ℤ) := by
    unfold phase t
    simp only [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_sub hN, Nat.cast_one]
    ring
  rw [he, sub_eq_zero, Int.ofNat_inj]

private theorem eq_zero_of_cast_zero {G : ℕ} {x : ℤ}
    (hx : |x| < (G:ℤ)) (hz : (x : ZMod G) = 0) : x = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd x G).mp hz
  by_contra hn
  have hNat := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
  have hlo : (G:ℤ) ≤ |x| := by simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hNat
  exact (not_le_of_gt hx) hlo

theorem determinant_iff {a b M N Y G : ℕ}
    (ha : Y ≤ a ∧ a < 2*Y) (hb : Y ≤ b ∧ b < 2*Y)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hG : 2*Y < G) :
    b*(M-1) = a*(N-1) ↔ |t a b M N| ≤ (Y:ℤ) ∧ (phase a b M N : ZMod G) = 0 := by
  constructor
  · intro he
    have hz := (phase_eq_zero_iff hM hN).mpr he
    refine ⟨?_, by rw [hz, Int.cast_zero]⟩
    rw [abs_le]
    unfold phase at hz
    omega
  · rintro ⟨ht, hz⟩
    have hG' : 2*(Y:ℤ) < (G:ℤ) := by exact_mod_cast hG
    exact (phase_eq_zero_iff hM hN).mp (eq_zero_of_cast_zero ((phase_lt ha hb ht).trans hG') hz)

end BPSW.ArcGate

#check @BPSW.ArcGate.phase_lt
#check @BPSW.ArcGate.determinant_iff
#print axioms BPSW.ArcGate.phase_lt
#print axioms BPSW.ArcGate.determinant_iff
