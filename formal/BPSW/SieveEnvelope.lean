import BPSW.SieveFree

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveMain BPSW.ShortJoin BPSW.SieveRadical BPSW.SieveFree

namespace BPSW.SieveEnvelope

variable {Q S : Finset ℕ} {D d P z n : ℕ}

noncomputable def cost (D n : ℕ) (S : Finset ℕ) := g (required D n \ S)

theorem pos (D n : ℕ) (S : Finset ℕ) : 0 ≤ cost D n S :=
  SieveFree.pos fun p hp => prime D n p (Finset.mem_sdiff.mp hp).1

theorem lift (hQ : Primes Q) (hs : Q ⊆ S) :
    (∑ r ∈ Q, if n ∣ D * modulus Q * r then 1/(r:ℝ) else 0) ≤
      cost D n S * Q.card := by
  rw [mul_comm (cost D n S),← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun r hr => ?_
  split
  · next h =>
    have hp : Primes {r} := by simpa [Primes] using hQ r hr
    have hh := missing hQ hp hs (D := D) (n := n) (by simpa [modulus] using h)
    have he : required D n \ S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hmem
      have hpr : p = r := Finset.mem_singleton.mp (hh hmem)
      exact (Finset.mem_sdiff.mp hmem).2 (hpr ▸ hs hr)
    simpa [cost,he,g] using (one_div_le_one_div_of_le zero_lt_one
      (show (1:ℝ) ≤ r by exact_mod_cast (hQ r hr).one_le))
  · exact pos _ _ _

theorem envelope (hQ : Primes Q) (hs : Q ⊆ S) (hd : SievePaid.small ∣ d)
    (hz : 1 < z) (P D n : ℕ) :
    localFee (indices (primes d P z Q) z) Q D n ≤ cost D n S * (factor z + S.card) := by
  let U := primes d P z Q
  let A := (indices U z).filter fun W => n ∣ D * modulus Q * modulus W
  have hp : Primes U := fun p h => (Finset.mem_filter.mp h).2.1
  have hi : inside A U := fun W hw =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  have hr : Primes (required D n \ S) := fun p h =>
    prime D n p (Finset.mem_sdiff.mp h).1
  rw [localFee,← Finset.sum_filter,mul_add]
  refine add_le_add ?_ ((lift hQ hs).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card hs)) (pos D n S)))
  refine (peel A hp hr hi ?_).trans (mul_le_mul_of_nonneg_left (mass hd P Q hz) (pos D n S))
  intro W hw
  exact missing hQ (fun p h => hp p (hi W hw h)) hs (Finset.mem_filter.mp hw).2

end BPSW.SieveEnvelope

#check @BPSW.SieveEnvelope.pos
#check @BPSW.SieveEnvelope.lift
#check @BPSW.SieveEnvelope.envelope
#print axioms BPSW.SieveEnvelope.pos
#print axioms BPSW.SieveEnvelope.lift
#print axioms BPSW.SieveEnvelope.envelope
