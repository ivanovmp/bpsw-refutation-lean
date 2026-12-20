import BPSW.PairTags
import BPSW.PairPrice
import BPSW.PairShort

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PairCost


open BPSW.BandFamily BPSW.BandGrid BPSW.PairTags BPSW.PairOverlap BPSW.PairFiber

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ} {K b k y H V N : ℕ}

theorem bound (hb : 32 ≤ b) (hN : 2*N = 2^b)
    (h : Family K b I P) (hg : 244 ≤ g K b) (hk : 2 ≤ k) (hy : y ≤ k)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4) :
    |(∑ l ∈ Finset.Icc 1 (2*N/2^y), (TagRect.vector I P S T D B y l)^2) -
      off (tags I P y) (2*N/2^y) (F S T D B)| ≤
        (N:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10 / 2 := by
  let J := 2*N/2^y
  have hh : Real.log J ≤ b := by
    by_cases h0 : J = 0
    · simp [h0]
    have hj : J ≤ 2^b := (Nat.div_le_self _ _).trans_eq hN
    have hu := Real.log_le_log (by positivity : 0 < (J:ℝ)) (Nat.cast_le.mpr hj)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hu
    exact hu.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2)
  have he (l : ℕ) := PairTags.vector h (by omega : 1 ≤ g K b) D B (S := S) (T := T)
    (fun u hu v hv' => Nat.mul_pos (Finset.mem_Icc.mp (hs hu)).1 (Finset.mem_Icc.mp (ht hv')).1) y l
  simp_rw [he]
  have ha (a : ℕ) (ha : a ∈ tags I P y) :
      0 < a ∧ a ≤ 2*2^y ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^24 < p := by
    obtain ⟨hl,_,hu,hp⟩ := PairTags.bounds h hg y a ha
    exact ⟨hl,hu.le,hp⟩
  refine le_trans ?_ (PairPrice.price hb (by positivity : 0 < (2:ℕ)^y) rfl hh)
  refine PairOverlap.bound (Nat.one_le_pow _ _ (by omega)) ha
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by positivity))) ?_
  intro a _
  rcases PairShort.bound (by positivity : 0 < (2:ℕ)^y)
    (Nat.pow_le_pow_right (by decide) hy) hk hv hx with hu|hu
  · exact PairFiber.bound hd hs (by positivity) hu a
  · simp_rw [PairFiber.swap S T D B a]
    exact PairFiber.bound (fun v hv' u hu' => by rw [mul_comm]; exact hd u hu' v hv')
      ht (by positivity) hu a

end BPSW.PairCost

#check @BPSW.PairCost.bound
#print axioms BPSW.PairCost.bound
