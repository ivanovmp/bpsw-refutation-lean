import BPSW.MinorFrame
import Mathlib.Algebra.Field.ZMod

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open BPSW.MinorLine (Vec)
open BPSW.MinorFrame (primitive)

namespace BPSW.MinorProjective

noncomputable def code (p : ℕ) (z : Vec) : Fin (p+1) := by
  classical
  exact if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    if (z.1 : ZMod p) = 0 then
      Fin.last p
    else
      ⟨((z.2 : ZMod p) / (z.1 : ZMod p)).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩
  else 0

private theorem reduced_nonzero {p : ℕ} (hp : p.Prime) {z : Vec} (hz : primitive z) :
    (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0 := by
  by_cases h₁ : (z.1 : ZMod p) = 0
  · right
    intro h₂
    have hd₁ := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z.1 p).mp h₁)
    have hd₂ := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z.2 p).mp h₂)
    have hd := Nat.dvd_gcd hd₁ hd₂
    rw [show z.1.natAbs.gcd z.2.natAbs = 1 from hz] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  · exact Or.inl h₁

theorem eq_iff_of_nonzero {p : ℕ} (hp : p.Prime) {z v : Vec}
    (hz : (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0)
    (hv : (v.1 : ZMod p) ≠ 0 ∨ (v.2 : ZMod p) ≠ 0) :
    code p z = code p v ↔ (p : ℤ) ∣ MinorLine.det z v := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hval (x : Vec) : (code p x).val =
      if (x.1 : ZMod p) = 0 then p else ((x.2 : ZMod p) / (x.1 : ZMod p)).val := by
    simp only [code, dif_pos hp]
    split <;> rfl
  rw [Fin.ext_iff, hval z, hval v, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [MinorLine.det, Int.cast_sub, Int.cast_mul, sub_eq_zero]
  by_cases hz₁ : (z.1 : ZMod p) = 0
  · by_cases hv₁ : (v.1 : ZMod p) = 0
    · simp [hz₁, hv₁]
    · have hz₂ := hz.resolve_left (fun h => h hz₁)
      have hl := ZMod.val_lt ((v.2 : ZMod p) / (v.1 : ZMod p))
      rw [if_pos hz₁, if_neg hv₁, hz₁, zero_mul]
      exact iff_of_false hl.ne' (fun he => (mul_ne_zero hz₂ hv₁) he.symm)
  · by_cases hv₁ : (v.1 : ZMod p) = 0
    · have hv₂ := hv.resolve_left (fun h => h hv₁)
      have hl := ZMod.val_lt ((z.2 : ZMod p) / (z.1 : ZMod p))
      rw [if_neg hz₁, if_pos hv₁, hv₁, mul_zero]
      exact iff_of_false hl.ne (mul_ne_zero hz₁ hv₂)
    · rw [if_neg hz₁, if_neg hv₁, (ZMod.val_injective p).eq_iff,
        div_eq_div_iff hz₁ hv₁, mul_comm (v.2 : ZMod p)]
      exact eq_comm

theorem eq_iff {p : ℕ} (hp : p.Prime) {z v : Vec} (hz : primitive z) (hv : primitive v) :
    code p z = code p v ↔ (p : ℤ) ∣ MinorLine.det z v :=
  eq_iff_of_nonzero hp (reduced_nonzero hp hz) (reduced_nonzero hp hv)

theorem line {p : ℕ} (hp : p.Prime) {z : Vec} (hz : primitive z) {u c : ℤ}
    (hc : primitive (u,c)) :
    (p : ℤ) ∣ MinorLine.dot u c z ↔ code p z = code p (-c,u) := by
  have hv : primitive (-c,u) := by
    change (-c).natAbs.Coprime u.natAbs
    rw [Int.natAbs_neg]
    exact Nat.Coprime.symm hc
  have he : MinorLine.det z (-c,u) = MinorLine.dot u c z := by
    dsimp [MinorLine.det, MinorLine.dot]
    ring
  rw [← he]
  exact (eq_iff hp hz hv).symm

end BPSW.MinorProjective

#check @BPSW.MinorProjective.code
#check @BPSW.MinorProjective.eq_iff_of_nonzero
#check @BPSW.MinorProjective.eq_iff
#check @BPSW.MinorProjective.line
#print axioms BPSW.MinorProjective.eq_iff_of_nonzero
#print axioms BPSW.MinorProjective.eq_iff
#print axioms BPSW.MinorProjective.line
