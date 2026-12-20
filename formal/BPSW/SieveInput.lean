import BPSW.SieveRaw

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 630000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask
open BPSW.SieveShape BPSW.SieveMain BPSW.SieveSpectral BPSW.SieveAverage
open BPSW.SieveRaw BPSW.SieveGeometry BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample

namespace BPSW.SieveInput

variable {ι : Type*} [Fintype ι] {d P z N E L n Y : ℕ} (G : Pool ι d)
    {T B Q S : Finset ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w : ℕ → ℝ} {e t M : ℝ} {except : Packet → Prop} {C : Finset (U P)}

theorem restrict (h : Data T S P d z w) (hs : Q ⊆ S) : Data T Q P d z w := by
  have hd : modulus Q ∣ modulus S := Finset.prod_dvd_prod_of_subset _ _ _ hs
  refine ⟨fun p hp => h.primes p (hs hp),h.hp,h.pd,h.pq.of_dvd_right hd,
    h.dq.of_dvd_right hd,h.small,?_⟩
  intro a ha hw
  obtain ⟨hp,hl,hP,hc,hq⟩ := h.supp a ha hw
  exact ⟨hp,hl,hP,hc,hq.of_dvd_right hd⟩

/-- All sample-dependent inputs concern only the index bound from
the torsion of the retained units. There are no assumptions about
how many primes lie in any prescribed residue classes. -/
theorem supply [NeZero d] [NeZero P] (A : ℕ) (hz : 1 < z)
    (h : Data T G.S P d z w) (hc : Balanced C except)
    (hM : 0 < M) (hw : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ M)
    (hn : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ N)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e) (ht : 0 < t)
    (hi : ∀ i ∈ I, feasible (P*d^2) i.1) (hb : ∀ j ∈ B, feasible (P*d^2) j)
    (hr : RawBound T w (P*d^2) N I u B e except)
    (hm : budget (P*d^2) I Sigma.fst (fun i => (factor z + G.K) / t * u i) +
      budget (P*d^2) B id (fun _ => (↑(z^441 : ℕ) : ℝ)) ≤ 1/100)
    (hg : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      Terms P d z G.K G.z E L n Y Q C (∑ a ∈ T, w a) e t M) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  have hd : SievePaid.small ∣ P*d^2 :=
    dvd_mul_of_dvd_right (h.small.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
  have hv := raw hc hM hw (fun a ha hne => (h.supp a ha hne).1)
  have hw' (a) (ha : a ∈ T) := (hw a ha).1
  refine SieveSupply.supply G (h := C.card) h.small hz
    (mul_pos (NeZero.pos P) (pow_pos (NeZero.pos d) _)) hd hw' hv hu he ht hi hb hr hm ?_
  intro Q hs hk
  exact geometry A (restrict h hs) hc.cancel G.hz G.hX.le
    (fun p hp => (G.hs p (hs hp)).1) (fun p hp => (G.hs p (hs hp)).2)
    hk hn hz hw' he (hg Q hs hk)

end BPSW.SieveInput

#check @BPSW.SieveInput.restrict
#check @BPSW.SieveInput.supply
#print axioms BPSW.SieveInput.restrict
#print axioms BPSW.SieveInput.supply
