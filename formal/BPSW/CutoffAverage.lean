import BPSW.CutoffFiber
import BPSW.CutoffPrice

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.CutoffFiber ArithmeticFunction

namespace BPSW.CutoffAverage

variable {D L Q n : ℕ}

noncomputable def cost (Q : ℕ) (x : Grid D L) :=
  ∑ i, Real.log (Nat.gcd (res (x i)) Q)

theorem nonneg (hQ : 0 < Q) (x : Grid D L) : 0 ≤ cost Q x := by
  refine Finset.sum_nonneg fun i _ => Real.log_nonneg ?_
  exact_mod_cast (Nat.gcd_pos_of_pos_right (res (x i)) hQ : 1 ≤ _)

theorem local_sum (hQ : 0 < Q) (a : ℕ) :
    Real.log (Nat.gcd a Q) =
      ∑ m ∈ Q.divisors, if m ∣ a then vonMangoldt m else 0 := by
  have he : Q.divisors.filter (fun m => m ∣ a) = (Nat.gcd a Q).divisors := by
    ext m
    simp only [Finset.mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,
      hQ.ne',(Nat.gcd_pos_of_pos_right a hQ).ne',ne_eq,not_false_eq_true,and_true]
    exact and_comm
  rw [← Finset.sum_filter,he,vonMangoldt_sum]

variable [NeZero L]

theorem mean (hl : 1 < L) (hQ : Q ∣ L) (i : Fin D) :
    (∑ x : Grid D L, Real.log (Nat.gcd (res (x i)) Q)) =
      (Fintype.card (Grid D L):ℝ) * (∑ m ∈ Q.divisors, vonMangoldt m / m.totient) := by
  have hp := Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)
  simp_rw [local_sum hp]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := (Nat.dvd_of_mem_divisors hm).trans hQ
  have hs : Local 1 (Finset.univ : Finset (Grid D L)) i := fun _ _ _ _ _ => Finset.mem_univ _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,ratio hl (one_dvd L) hd
    (Nat.coprime_one_left m) hs,Finset.card_univ]
  ring

theorem upper (hl : 1 < L) (hQ : Q ∣ L) (h : ∀ p ∈ Q.primeFactors, p ≤ 2^n) :
    (∑ x : Grid D L, cost Q x) ≤
      (Fintype.card (Grid D L):ℝ) * (48 * D * (n:ℝ)) := by
  unfold cost
  rw [Finset.sum_comm]
  simp_rw [mean hl hQ, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₁ := CutoffPrice.bound (Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)) h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
    (Nat.cast_nonneg (Fintype.card (Grid D L)))) (Nat.cast_nonneg D)).trans_eq ?_
  ring

end BPSW.CutoffAverage

#check @BPSW.CutoffAverage.nonneg
#check @BPSW.CutoffAverage.local_sum
#check @BPSW.CutoffAverage.mean
#check @BPSW.CutoffAverage.upper
#print axioms BPSW.CutoffAverage.nonneg
#print axioms BPSW.CutoffAverage.local_sum
#print axioms BPSW.CutoffAverage.mean
#print axioms BPSW.CutoffAverage.upper
