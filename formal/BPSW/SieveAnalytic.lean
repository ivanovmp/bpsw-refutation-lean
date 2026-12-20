import BPSW.SieveSmall

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask
open BPSW.SieveShape BPSW.SieveMain BPSW.SieveSpectral BPSW.SieveAverage
open BPSW.SieveRaw BPSW.SieveGeometry BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample
open BPSW.SieveBands BPSW.SieveWindow

namespace BPSW.SieveAnalytic

variable {ι : Type*} [Fintype ι] {d P z N E L n Y Y₀ F R : ℕ} (G : Pool ι d)
    {T : Finset ℕ} {w : ℕ → ℝ} {e t M b c l : ℝ} {except : Packet → Prop} {C : Finset (U P)}

/-- There is no separate analytic assumption in the high range.
Only a pointwise small-conductor estimate and a first moment
through F remain, besides the weight mass and scalar checks. -/
theorem supply [NeZero d] [NeZero P] (A : ℕ) (hz : 1 < z)
    (h : Data T G.S P d z w) (hc : Balanced C except)
    (hM : 0 < M) (hw : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ M)
    (hn : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ N)
    (he : 0 < e) (ht : 0 < t) (hR : 0 < R) (hb : 0 ≤ b)
    (hp : Primes T) (hx : ∀ a ∈ T, a ≤ Y) (hY : 0 < Y) (hy : 0 < Y₀)
    (hl : ∀ a ∈ T, w a ≠ 0 → Y₀ < a ∧ |w a| ≤ l/(a:ℝ))
    (s : Cover Y F N)
    (hsmall : ∀ i ∈ packets (P*d^2) R except, value T w i ≤ b)
    (hmean : (∑ i ∈ packets (P*d^2) F except, value T w i) ≤ c)
    (hm : SieveSmall.cap (P*d^2) R b c ((factor z + G.K) / t) +
      high s (P*d^2) (z^441) Y₀ l e ≤ 1/100)
    (hg : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      Terms P d z G.K G.z E L n Y Q C (∑ a ∈ T, w a) e t M) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  refine SieveInput.supply G A hz h hc hM hw hn (fun i _ => norm_nonneg _)
    he.le ht (fun i hi => (mem.mp hi).2.1) (fun _ hj => feasible_bad hj)
    (SieveBands.raw T w (P*d^2) F N he.le except) ?_ hg
  have ha := div_nonneg (add_nonneg (factor_pos hz).le (Nat.cast_nonneg G.K)) ht.le
  exact (add_le_add (SieveSmall.bound ha hb hR hsmall hmean)
    (SieveBands.upper s hp hx hY hy hl he (P*d^2) (z^441))).trans hm

end BPSW.SieveAnalytic

#check @BPSW.SieveAnalytic.supply
#print axioms BPSW.SieveAnalytic.supply
