import BPSW.SieveBound

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveSubtract BPSW.SieveLower
open BPSW.SieveBound BPSW.SievePrimitive BPSW.ShortJoin BPSW.ShortCount

namespace BPSW.SieveLoss

noncomputable def g (W : Finset ℕ) := ∏ p ∈ W, density p

noncomputable def tail (A : Family) (Q : Finset ℕ) (D : ℕ)
    (I : Finset Packet) (u : Packet → ℝ) :=
  (∑ W ∈ A, g W * fee I u (D * modulus Q * modulus W)) +
    ∑ r ∈ Q, (1/(r:ℝ)) * fee I u (D * modulus Q * r)

noncomputable def liftPrice (T : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) :=
  ∑ a ∈ T, if r^2 ∣ a+1 then w a else 0

noncomputable def invSum (Q : Finset ℕ) := ∑ r ∈ Q, 1/(r:ℝ)

variable {T Q : Finset ℕ} {d P z D : ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w : ℕ → ℝ} {μ c E : ℝ}

/-- c includes the balanced density, the paid class density and
the reciprocal of the actual subgroup index. E is the upper
conductor cap multiplied by the number of permitted points. -/
theorem bound (A : Family) (ha : A = indices (primes d P z Q) z)
    (hmain : ∀ W ∈ A, |price T w hits W - (c * g W) * μ| ≤
      c * g W * fee I u (D * modulus Q * modulus W) + E)
    (hlift : ∀ r ∈ Q, liftPrice T w r ≤
      c * (1/(r:ℝ)) * (μ + fee I u (D * modulus Q * r)) + E) :
    loss T Q d P z w (c * μ) ≤
      c * (tail A Q D I u + μ * invSum Q) + (A.card + (Q.card:ℝ)) * E := by
  rw [loss,← ha]
  unfold ShortSieve.err
  have hh (W) (hw : W ∈ A) :
      |price T w hits W - c * μ * (∏ i ∈ W, density i)| ≤
        c * (g W * fee I u (D * modulus Q * modulus W)) + E := by
    simpa only [g,mul_assoc,mul_comm,mul_left_comm] using hmain W hw
  have hh' (r) (hr : r ∈ Q) :
      liftPrice T w r ≤ c * ((1/(r:ℝ)) * fee I u (D * modulus Q * r)) +
        (c * μ) * (1/(r:ℝ)) + E := by
    exact (hlift r hr).trans_eq (by ring)
  refine le_trans (add_le_add (Finset.sum_le_sum hh) (Finset.sum_le_sum hh')) ?_
  simp only [tail,invSum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  exact le_of_eq (by ring)

noncomputable def localFee (A : Family) (Q : Finset ℕ) (D n : ℕ) :=
  (∑ W ∈ A, if n ∣ D * modulus Q * modulus W then g W else 0) +
    ∑ r ∈ Q, if n ∣ D * modulus Q * r then 1/(r:ℝ) else 0

/-- After reversing the summation order the index of the actual
subgroup has disappeared from the conductor majorant. -/
theorem expand (A : Family) (Q : Finset ℕ) (D : ℕ) (I : Finset Packet) (u : Packet → ℝ) :
    tail A Q D I u = ∑ i ∈ I, localFee A Q D i.1 * u i := by
  unfold tail localFee fee
  simp only [Finset.sum_filter,Finset.mul_sum,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun W _ => ?_
    by_cases h : i.fst ∣ D * modulus Q * modulus W <;> simp [h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h : i.fst ∣ D * modulus Q * r <;> simp [h]

end BPSW.SieveLoss

#check @BPSW.SieveLoss.bound
#check @BPSW.SieveLoss.expand
#print axioms BPSW.SieveLoss.bound
#print axioms BPSW.SieveLoss.expand
