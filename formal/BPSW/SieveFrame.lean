import BPSW.SieveShape

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveLower BPSW.SieveScreen BPSW.SieveLoss
open BPSW.SieveTransition BPSW.SieveShape

namespace BPSW.SieveFrame

variable {T Q S : Finset ℕ} {P d z N X K : ℕ} {w : ℕ → ℝ}

theorem count (U : Finset ℕ) (hu : Primes U) (z : ℕ) :
    (indices U z).card ≤ z^441 := by
  let A := indices U z
  have he (W) (hw : W ∈ A) : (modulus W).primeFactors = W :=
    Nat.primeFactors_prod fun _ h => hu _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hw).1 h)
  have hi : Set.InjOn modulus ↑A := by
    intro W hw V hv h
    exact (he W hw).symm.trans ((congrArg Nat.primeFactors h).trans (he V hv))
  have hs : A.image modulus ⊆ Finset.Icc 1 (z^441) := by
    intro m hm
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_Icc.mpr
      ⟨Finset.prod_pos fun p hp => (hu p (Finset.mem_powerset.mp ha hp)).pos,hb⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi,Nat.card_Icc] at hh
  simpa using hh

theorem inv_le {x : ℕ} (hx : 0 < x) (h : ∀ p ∈ Q, x ≤ p) (hK : Q.card ≤ K) :
    invSum Q ≤ (K:ℝ) / x := by
  calc
    _ ≤ ∑ _p ∈ Q, 1/(x:ℝ) := Finset.sum_le_sum fun p hp =>
      one_div_le_one_div_of_le (by exact_mod_cast hx) (Nat.cast_le.mpr (h p hp))
    _ = (Q.card:ℝ) / x := by rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (Nat.cast_nonneg _)

theorem frame [NeZero P] [NeZero d] (h : Data T Q P d z w) (hX : 1 ≤ X)
    (hx : ∀ p ∈ Q, p ≤ X) (hK : Q.card ≤ K)
    (hn : (P*d^2) * X^K * max (z^441) X ≤ N) : Frame Q (P*d^2) d P z N := by
  have hu : modulus Q ≤ X^K := by
    refine le_trans (Finset.prod_le_prod' hx) ?_
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right hX hK
  have hb (m : ℕ) (hm : m ≤ max (z^441) X) : P*d^2 * modulus Q * m ≤ N :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hm).trans hn
  refine ⟨mul_pos (NeZero.pos P) (pow_pos (NeZero.pos d) _),h.primes,?_,?_,hb _ (le_max_left _ _),
    fun r hr => hb _ ((hx r hr).trans (le_max_right _ _))⟩
  · intro p hp
    have hh : p ∣ modulus Q := Finset.dvd_prod_of_mem _ hp
    exact (h.primes p hp).coprime_iff_not_dvd.mp
      ((h.pq.of_dvd_right hh).symm.mul_right ((h.dq.of_dvd_right hh).symm.pow_right 2))
  · intro p hp
    obtain ⟨ha,hb,_,_⟩ := off h hp
    exact (Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd.mp (ha.mul_right (hb.pow_right 2))

end BPSW.SieveFrame

#check @BPSW.SieveFrame.count
#check @BPSW.SieveFrame.inv_le
#check @BPSW.SieveFrame.frame
#print axioms BPSW.SieveFrame.count
#print axioms BPSW.SieveFrame.inv_le
#print axioms BPSW.SieveFrame.frame
