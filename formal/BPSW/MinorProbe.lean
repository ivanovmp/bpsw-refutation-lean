import BPSW.ArcGate
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorProbe


open BPSW.ArcGate
variable {a c u n r s j D V n' : ℕ} {z w : ℤ}

def Bad (j A B x s : ℕ) : Prop :=
  ∃ w : ℤ, w ≠ 0 ∧ B*w.natAbs ≤ A*s ∧ (x:ℤ)*w ≡ (j:ℤ) [ZMOD (s:ℤ)]

theorem transfer (hz : t a c (u*n) (r*s) = z)
    (hw : (↑(D*c*u:ℕ):ℤ)*w ≡ (j:ℤ) [ZMOD (s:ℤ)]) :
    (D:ℤ)*z*w ≡ (↑(j*n:ℕ):ℤ) [ZMOD (s:ℤ)] := by
  rw [Int.modEq_iff_dvd] at hw ⊢
  obtain ⟨d,hd⟩ := hw
  use d*n + D*a*r*w
  rw [← hz,t]
  push_cast at hd ⊢
  linear_combination (n:ℤ)*hd

theorem unique (h : s.Coprime j) (hs : V < s)
    (h1 : V < n ∧ n ≤ 2*V) (h2 : V < n' ∧ n' ≤ 2*V)
    (he : (↑(j*n:ℕ):ℤ) ≡ (↑(j*n':ℕ):ℤ) [ZMOD (s:ℤ)]) : n = n' := by
  have hf := Nat.ModEq.cancel_left_of_coprime h (Int.natCast_modEq_iff.mp he)
  have he' : n-V ≡ n'-V [MOD s] := by
    rw [Nat.modEq_iff_dvd,Nat.cast_sub h1.1.le,Nat.cast_sub h2.1.le]
    ring_nf
    have hd := Nat.modEq_iff_dvd.mp hf
    ring_nf at hd
    exact hd
  change (n-V)%s = (n'-V)%s at he'
  rw [Nat.mod_eq_of_lt (by omega : n-V < s),Nat.mod_eq_of_lt (by omega : n'-V < s)] at he'
  omega

end BPSW.MinorProbe

#check @BPSW.MinorProbe.transfer
#check @BPSW.MinorProbe.unique
#print axioms BPSW.MinorProbe.transfer
#print axioms BPSW.MinorProbe.unique
