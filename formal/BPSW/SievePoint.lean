import BPSW.SieveAnalytic
import BPSW.SieveMean

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask
open BPSW.SieveShape BPSW.SieveMain BPSW.SieveSpectral BPSW.SieveAverage
open BPSW.SieveRaw BPSW.SieveGeometry BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample
open BPSW.SieveBands BPSW.SieveWindow

open BPSW.SieveMean

namespace BPSW.SievePoint

variable {ι : Type*} [Fintype ι] {d P z N E L n Y Y₀ F R k u : ℕ} (G : Pool ι d)
    {e t b : ℝ} {except : Packet → Prop} {C : Finset (U P)} {g : ℕ → ℝ}

noncomputable def height (Y : ℕ) := 1 + Real.log Y

theorem data [NeZero d] [NeZero P] (hP : P = 1 ∨ P.Prime)
    (hpd : P.Coprime d) (hpq : P.Coprime (modulus G.S)) (hdq : d.Coprime (modulus G.S))
    (hsmall : SievePaid.small ∣ d) (hX : G.X ≤ Y₀) (hZ : z ≤ Y₀)
    (hp : P ≤ Y₀) (hd : d ≤ Y₀) (Y : ℕ) (g : ℕ → ℝ) :
    Data (tags Y₀ Y) G.S P d z (w g) := by
  refine ⟨G.highPrime,hP,hpd,hpq,hdq,hsmall,?_⟩
  intro a ha _
  obtain ⟨ht,hpr⟩ := Finset.mem_filter.mp ha
  have ha0 := (Finset.mem_Ioc.mp ht).1
  have hc (m : ℕ) [NeZero m] (hm : m ≤ Y₀) : a.Coprime m :=
    hpr.coprime_iff_not_dvd.mpr fun h =>
      (hm.trans_lt ha0).not_ge (Nat.le_of_dvd (NeZero.pos m) h)
  refine ⟨hpr,hZ.trans_lt ha0,hc _ hp,hc _ hd,?_⟩
  exact Nat.coprime_prod_right_iff.mpr fun p hm =>
    (Nat.coprime_primes hpr (G.highPrime _ hm)).mpr
      (ne_of_gt (((G.hs _ hm).2.trans hX).trans_lt ha0))

theorem weight (hg : ∀ a ∈ Finset.Ioc Y₀ Y, 0 ≤ g a ∧ g a ≤ 1) {a : ℕ}
    (ha : a ∈ tags Y₀ Y) : 0 ≤ w g a ∧ w g a ≤ height Y / a := by
  obtain ⟨ht,hpr⟩ := Finset.mem_filter.mp ha
  obtain ⟨hl,hu⟩ := hg a ht
  have hp := Real.log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast hpr.pos)
  exact ⟨by unfold w; positivity,div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left hp hu).trans (SieveTypeTwo.upper hpr.pos (Finset.mem_Ioc.mp ht).2))
    (Nat.cast_nonneg _)⟩

/-- Only the principal mass and the small-conductor pointwise estimate
are still needed from the analytic theory of the auxiliary prime window. -/
theorem supply [NeZero d] [NeZero P] (A : ℕ) (hz : 1 < z)
    (hP : P = 1 ∨ P.Prime) (hpd : P.Coprime d) (hpq : P.Coprime (modulus G.S))
    (hdq : d.Coprime (modulus G.S)) (hpaid : SievePaid.small ∣ d)
    (hX : G.X ≤ Y₀) (hZ : z ≤ Y₀) (hp : P ≤ Y₀) (hd : d ≤ Y₀)
    (hc : Balanced C except)
    (hn : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ N)
    (he : 0 < e) (ht : 0 < t) (hR : 0 < R) (hb : 0 ≤ b)
    (hu : 0 < u) (hu' : u^2 ≤ Y₀) (hY : Y₀ ≤ Y) (hk : Y ≤ 2^k)
    (hw : ∀ a ∈ Finset.Ioc Y₀ Y, 0 ≤ g a ∧ g a ≤ 1) (hpeak : SieveInterval.Peak Y₀ Y g)
    (s : Cover Y F N)
    (hsmall : ∀ i ∈ packets (P*d^2) R except, ‖weighted Y₀ Y g i‖ ≤ b)
    (hm : SieveSmall.cap (P*d^2) R (b + error k Y₀ Y) (cost k u Y₀ Y F)
      ((factor z + G.K) / t) + high s (P*d^2) (z^441) Y₀ (height Y) e ≤ 1/100)
    (hg : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      Terms P d z G.K G.z E L n Y Q C (∑ a ∈ tags Y₀ Y, w g a) e t (height Y / Y₀)) :
    99/100 ≤ chance G.S G.p (event G (tags Y₀ Y) z E A L n Y) := by
  have h0 := (show 0 < u^2 by positivity).trans_le hu'
  have hy := h0.trans_le hY
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast hy)
  have hh : 0 < height Y := by unfold height; positivity
  refine SieveAnalytic.supply G A hz (data G hP hpd hpq hdq hpaid hX hZ hp hd Y g) hc
    (by positivity) ?_ hn he ht hR (by unfold error; positivity)
    (fun a ha => (Finset.mem_filter.mp ha).2)
    (fun a ha => (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).2) hy h0 ?_ s ?_
    (SieveMean.bound _ F except hu hu' hY hk hw hpeak) hm hg
  · intro a ha
    exact ⟨(weight hw ha).1,(weight hw ha).2.trans
      (div_le_div_of_nonneg_left hh.le (by positivity)
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1.le))⟩
  · intro a ha _
    rw [abs_of_nonneg (weight hw ha).1]
    exact ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1,(weight hw ha).2⟩
  · intro i hi
    exact (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add (hsmall i hi) (SieveMean.remove i h0 hY hk hw))

end BPSW.SievePoint

#check @BPSW.SievePoint.data
#check @BPSW.SievePoint.weight
#check @BPSW.SievePoint.supply
#print axioms BPSW.SievePoint.data
#print axioms BPSW.SievePoint.weight
#print axioms BPSW.SievePoint.supply
