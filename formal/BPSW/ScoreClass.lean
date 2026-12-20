import BPSW.ScoreCrt

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve BPSW.ScoreCrt BPSW.ScoreMask

namespace BPSW.ScoreClass

variable {F V R : Finset ℕ} {w : ℕ → ℝ} {m q b d : ℕ} {E : ℝ}

theorem prime_out (hp : Primes V) (hq : q.Prime) (hn : q ∉ V) :
    q.Coprime (modulus V) :=
  Nat.coprime_prod_right_iff.mpr fun p h =>
    (Nat.coprime_primes hq (hp p h)).mpr (fun he => hn (he.symm ▸ h))

theorem tot (hp : Primes V) :
    (modulus V).totient = ∏ p ∈ V, p.totient := by
  induction V using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p V hn ih =>
    have hv : Primes V := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hm : modulus (insert p V) = p * modulus V := Finset.prod_insert hn
    rw [hm,Nat.totient_mul (prime_out hv (hp _ (Finset.mem_insert_self _ _)) hn),
      Finset.prod_insert hn,ih hv]

theorem compare (R : Finset ℕ) (hp : Primes V) (hc : m.Coprime (modulus V))
    (hw : ∀ u ∈ F, w u ≠ 0 → u.Coprime m) :
    cost R V * avg F w (m * modulus V) =
      ∑ u ∈ F, w u * ((∏ q ∈ V, mask R u q) / (m.totient:ℝ)) := by
  rw [avg,Finset.sum_filter,Finset.sum_div,Finset.mul_sum,
    Nat.totient_mul hc,Nat.cast_mul,tot hp,Nat.cast_prod]
  refine Finset.sum_congr rfl fun u hu => ?_
  by_cases hn : w u = 0
  · simp [hn]
  have hm := hw u hu hn
  by_cases hv : u.Coprime (modulus V)
  · have hh (q) (hq : q ∈ V) : ¬q ∣ u :=
      (hp q hq).coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mp hv q hq).symm
    rw [if_pos (Nat.coprime_mul_iff_right.mpr ⟨hm,hv⟩),
      show (∏ q ∈ V, mask R u q) = ∏ q ∈ V, scale R q from
        Finset.prod_congr rfl fun q hq => if_neg (hh q hq)]
    simp only [scale,half,
      Finset.prod_div_distrib,cost]
    ring
  have hh : ¬∀ q ∈ V, u.Coprime q := fun hf => hv (Nat.coprime_prod_right_iff.mpr hf)
  push Not at hh
  obtain ⟨q,hq,hnq⟩ := hh
  have hd : q ∣ u := by
    by_contra he
    exact hnq ((hp q hq).coprime_iff_not_dvd.mpr he).symm
  have hz : (∏ q ∈ V, mask R u q) = 0 :=
    Finset.prod_eq_zero hq (if_pos hd)
  rw [hz,if_neg (fun h => hv (Nat.coprime_mul_iff_right.mp h).2)]
  simp

theorem difference (R : Finset ℕ) (hp : Primes V) (hs : ∀ q ∈ V, 5 ≤ q)
    (hc : m.Coprime (modulus V)) (hb : b.Coprime m)
    (hw : ∀ u ∈ F, w u ≠ 0 → u.Coprime m) (h : Dist F w (m * modulus V) E) :
    |(∑ u ∈ F, w u * ((if m ∣ u+b then ∏ q ∈ V, -hit R (u+1) q else 0) -
      (∏ q ∈ V, -mask R u q) / (m.totient:ℝ)))| ≤ cost R V * E := by
  have ha := expand R hp hs (Nat.coprime_prod_right_iff.mp hc) hb rfl h
  rw [compare R hp hc hw,side,Finset.sum_filter,← Finset.sum_sub_distrib] at ha
  have hh := mul_le_mul_of_nonneg_left ha (abs_nonneg ((-1:ℝ)^V.card))
  rw [← abs_mul,Finset.mul_sum,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hh
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => |t|) (Finset.sum_congr rfl ?_))) hh
  intro u _
  rw [Finset.prod_neg,Finset.prod_neg]
  split <;> ring

end BPSW.ScoreClass

#check @BPSW.ScoreClass.prime_out
#check @BPSW.ScoreClass.tot
#check @BPSW.ScoreClass.compare
#check @BPSW.ScoreClass.difference
#print axioms BPSW.ScoreClass.prime_out
#print axioms BPSW.ScoreClass.tot
#print axioms BPSW.ScoreClass.compare
#print axioms BPSW.ScoreClass.difference
