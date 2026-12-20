import BPSW.MinorRowMean
import BPSW.MinorBezout

set_option Elab.async false

namespace BPSW.MinorAllowedProgression

open MinorLine (Vec)
open MinorFrame (primitive)
open MinorRepresentative (lines)

def H (T : Finset ℕ) (z : ℕ → Vec) (s d i : ℕ) : Prop :=
  ∃ c : ℤ, (i:ℤ)*d-(s:ℤ)*c = 1 ∧ lines T z i c

/-- The compatible upper coordinates form one progression of step
s times the product of the local prime moduli. -/
theorem allowed {T : Finset ℕ} {z : ℕ → Vec} {s d : ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) (hz : ∀ p ∈ T, primitive (z p))
    (hc : s.Coprime d) (ha : MinorShift.allowed T z s d) :
    ∃ r : ℤ, ∀ i : ℕ, H T z s d i ↔ (↑(s*MinorRowMean.modN T:ℕ):ℤ) ∣ (i:ℤ)-r := by
  obtain ⟨u, c, hu⟩ := (MinorBezout.coprime_iff s d).mp hc
  obtain ⟨a, ha'⟩ := (MinorShift.exists_iff ht hz hu).mpr ha
  let v := u+a*(s:ℤ)
  let b := c+a*(d:ℤ)
  have hv : v*(d:ℤ)-(s:ℤ)*b = 1 := by
    dsimp only [v, b]
    linear_combination hu
  have hvline : lines T z (v+0*(s:ℤ)) (b+0*(d:ℤ)) := by
    simpa only [zero_mul, add_zero] using (show lines T z v b from ha')
  have hperiod (t : ℤ) :
      lines T z (v+t*(s:ℤ)) (b+t*(d:ℤ)) ↔ (MinorRowMean.modN T:ℤ) ∣ t := by
    simpa only [sub_zero, MinorRowMean.modN] using MinorShift.period ht hz hv (r := 0) hvline t
  refine ⟨v, fun i => ?_⟩
  constructor
  · rintro ⟨c', hdet, hline⟩
    obtain ⟨t, hti, htc⟩ := MinorBezout.shift hv hdet
    have hdvd := (hperiod t).mp (by rwa [← hti, ← htc])
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    rw [Nat.cast_mul]
    linear_combination hti + (s:ℤ)*hk
  · rintro ⟨k, hk⟩
    let t := (MinorRowMean.modN T:ℤ)*k
    have hti : (i:ℤ) = v+t*(s:ℤ) := by
      rw [Nat.cast_mul] at hk
      dsimp only [t]
      linear_combination hk
    refine ⟨b+t*(d:ℤ), ?_, ?_⟩
    · rw [hti]
      linear_combination hv
    · rw [hti]
      exact (hperiod t).mpr ⟨k, rfl⟩

theorem not_allowed {T : Finset ℕ} {z : ℕ → Vec} {s d : ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) (hz : ∀ p ∈ T, primitive (z p))
    (hn : ¬ MinorShift.allowed T z s d) (i : ℕ) : ¬ H T z s d i := by
  rintro ⟨c, hdet, hline⟩
  apply hn
  exact (MinorShift.exists_iff ht hz hdet).mp
    ⟨0, by simpa only [zero_mul, add_zero] using hline⟩

end BPSW.MinorAllowedProgression

#check @BPSW.MinorAllowedProgression.allowed
#check @BPSW.MinorAllowedProgression.not_allowed
#print axioms BPSW.MinorAllowedProgression.allowed
#print axioms BPSW.MinorAllowedProgression.not_allowed
