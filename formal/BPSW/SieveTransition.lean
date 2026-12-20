import BPSW.SieveProject

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveSubtract BPSW.SieveMain BPSW.SieveEnvelope BPSW.ShortCount
open BPSW.SieveSpectral BPSW.SievePrimitive BPSW.SieveAverage BPSW.SieveProject

namespace BPSW.SieveTransition

variable {Q S T B : Finset ℕ} {D d P z N h K : ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w v : ℕ → ℝ} {e c t : ℝ} {except : Packet → Prop}

structure Shape (T Q : Finset ℕ) (D d P z h : ℕ) (w v : ℕ → ℝ)
    (except : Packet → Prop) (c : ℝ) : Prop where
  pos : 0 ≤ c
  main : ∀ W ∈ indices (primes d P z Q) z,
    Projects T w (D * modulus Q * modulus W) h except (c * g W) (price T v hits W)
  lift : ∀ r ∈ Q, liftPrice T v r = 0 ∨
    ∃ α, α ≤ c * (1/(r:ℝ)) ∧ Projects T w (D * modulus Q * r) h except α (liftPrice T v r)

structure Frame (Q : Finset ℕ) (D d P z N : ℕ) : Prop where
  pos : 0 < D
  prime : Primes Q
  paid : ∀ p ∈ Q, ¬p ∣ D
  off : ∀ p ∈ primes d P z Q, ¬p ∣ D
  size : D * modulus Q * z^441 ≤ N
  small : ∀ r ∈ Q, D * modulus Q * r ≤ N

theorem loss_le (hf : Frame Q D d P z N) (hs : Q ⊆ S) (hk : S.card ≤ K)
    (hd : SievePaid.small ∣ d) (hz : 1 < z) (hw : ∀ a ∈ T, 0 ≤ w a)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e)
    (hp : Shape T Q D d P z h w v except c) (hr : RawBound T w D N I u B e except)
    (ht : 0 < t)
    (hc : totalCost D I Sigma.fst (fun i => (factor z + K) / t * u i) S < 1)
    (hb : ∀ n ∈ B, (↑(z^441 : ℕ) : ℝ) * cost D n S < 1) :
    loss T Q d P z v (c * ∑ a ∈ T, w a) ≤
      c * (t + (∑ a ∈ T, w a) * invSum Q) +
        ((indices (primes d P z Q) z).card + (Q.card:ℝ)) * (h * e) := by
  have hq : 0 < D * modulus Q :=
    mul_pos hf.pos (Finset.prod_pos fun i hi => (hf.prime i hi).pos)
  have hZ : 1 ≤ z^441 := by
    have : 0 < z := by omega
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ this.ne')
  refine le_trans (bound _ rfl ?_ ?_) (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (tail_scale hf.prime hs hd hz P D hu hk ht hc) le_rfl) hp.pos) le_rfl)
  · intro W hW
    obtain ⟨hw',hl⟩ := Finset.mem_filter.mp hW
    have hsub := Finset.mem_powerset.mp hw'
    have hpr : Primes W := fun i hi => (Finset.mem_filter.mp (hsub hi)).2.1
    letI : NeZero (D * modulus Q * modulus W) :=
      ⟨(mul_pos hq (Finset.prod_pos fun i hi => (hpr i hi).pos)).ne'⟩
    exact error (hp.main W hW) hu he (SieveSpectral.upper hf.prime hpr hs hf.paid
      (fun p h => hf.off p (hsub h)) hf.pos
      ((Nat.mul_le_mul_left _ hl).trans hf.size) (Or.inl hl) hZ hb hr)
  · intro r hr'
    letI : NeZero (D * modulus Q * r) := ⟨(mul_pos hq (hf.prime r hr').pos).ne'⟩
    apply SieveProject.upper hw (mul_nonneg hp.pos (by positivity)) (hp.lift r hr') hu he
    have hpr : Primes {r} := by simpa [Primes] using hf.prime r hr'
    have hsub : ({r} : Finset ℕ) ⊆ Q := Finset.singleton_subset_iff.mpr hr'
    have hN : D * modulus Q * modulus {r} ≤ N := by simpa [modulus] using hf.small r hr'
    simpa [modulus] using SieveSpectral.upper hf.prime hpr hs hf.paid
      (fun p h => hf.paid p (hsub h)) hf.pos hN (Or.inr (hsub.trans hs)) hZ hb hr

end BPSW.SieveTransition

#check @BPSW.SieveTransition.loss_le
#print axioms BPSW.SieveTransition.loss_le
