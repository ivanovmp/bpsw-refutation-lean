import BPSW.ArcBad
import BPSW.ArcCost
import BPSW.PairShort

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcEstimate


open BPSW.ArcSums BPSW.PairFiber BPSW.PairOverlap
variable {G : ℕ} [NeZero G] {Y H V k N b : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

theorem bound (U : Finset (ZMod G)) (hb : 32 ≤ b) (hN : 2*N = 2^b)
    (hY : 0 < Y) (hk : 2 ≤ k) (hG : 2*Y < G)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ 2*N)
    (hc : (U.card:ℝ)/G ≤ 5*(b:ℝ)^192/Y)
    (hmaj : ‖total U Y (A ×ˢ A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 8)
    (hmin : ‖total (Finset.univ \ U) Y (good A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 4) :
    PairEnergy.main A S T D B ≤ (N:ℝ)*Y/(b:ℝ)^10 / 2 := by
  have hh : Real.log (↑(2*N:ℕ):ℝ) ≤ b := by
    rw [hN,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2
  have ha' (a : ℕ) (h : a ∈ A) := And.intro (ha a h).1 (And.intro (ha a h).2.1.le (ha a h).2.2)
  have he : ‖total U Y (bad A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 8 := by
    refine le_trans (ArcBad.bound U hY (Nat.one_le_pow _ _ (by omega)) ha' hu ?_)
      (ArcCost.price hb hY hh hc)
    have h' := PairShort.bound (by decide : 0 < (1:ℕ)) (Nat.one_le_pow _ _ (by decide)) hk hv hx
    rw [Nat.div_one] at h'
    rcases h' with h|h
    · exact PairFiber.bound hd hs (by positivity) h 1
    · simp_rw [PairFiber.swap S T D B 1]
      exact PairFiber.bound (fun v hv' u hu' => by rw [mul_comm]; exact hd u hu' v hv')
        ht (by positivity) h 1
  refine (ArcSums.bound U (fun a h => ⟨(ha a h).1,(ha a h).2.1⟩)
    (fun u h v h' => (hu u h v h').1.le) hG).trans ?_
  linarith only [hmaj,hmin,he]

end BPSW.ArcEstimate

#check @BPSW.ArcEstimate.bound
#print axioms BPSW.ArcEstimate.bound
