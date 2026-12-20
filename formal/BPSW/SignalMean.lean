import BPSW.SignalMatrix
import BPSW.SignalPhase
import BPSW.SignalSpacing
import BPSW.SignalHarmonic

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalMean


open BPSW.SignalPhase BPSW.ArcGrid BPSW.ArcNode BPSW.ArcSmooth
open scoped ComplexConjugate

variable {α : Type} {E : Finset α} {n : α → ℕ} {P X H : ℕ}

noncomputable def mat (H P m : ℕ) (u v : ℕ) :=
  ∑ k ∈ freq m, rot P H k u * conj (rot P H k v)

theorem kernel {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hH : 0 < H) (P m : ℕ) :
    mat H P m u v = ∑ k ∈ freq m, e (((Real.log u - Real.log v)/P)*(k:ℝ)) := by
  have he (t : ℝ) : conj (e t) = e (-t) := by
    unfold e
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring
  unfold mat rot
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he,← e_add,Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  congr 1
  ring

theorem row (hH : 0 < H) (hp : 0 < P) (hPX : 2*Real.log X ≤ (P:ℝ))
    (h : ∀ i ∈ E, n i ∈ Finset.Icc 1 X) (hi : Set.InjOn n E) (m : ℕ)
    (i : α) (hi' : i ∈ E) :
    (∑ j ∈ E, ‖mat H P m (n i) (n j)‖) ≤ 2*(m:ℝ)+1 + (P:ℝ)*X*(1+Real.log X) := by
  have ha := SignalHarmonic.bound (Finset.image_subset_iff.mpr h) (Finset.mem_image_of_mem n hi')
  rw [Finset.sum_image hi] at ha
  have he (j : α) (hj : j ∈ E) :
      ‖mat H P m (n i) (n j)‖ ≤ (if j = i then 2*(m:ℝ)+1 else 0) +
        ((P:ℝ)*X/2) * (1 / |(n i:ℝ) - n j|) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (h i hi')
    obtain ⟨hl',hu'⟩ := Finset.mem_Icc.mp (h j hj)
    rw [kernel hl hl' hH]
    by_cases hji : j = i
    · subst j
      have hh : (freq m).card = 2*m+1 := by rw [freq,Int.card_Icc]; omega
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_e,Finset.sum_const,nsmul_eq_mul,hh,mul_one,sub_self,abs_zero,
        div_zero,mul_zero,add_zero]
      push_cast
      exact le_rfl
    rw [if_neg hji,zero_add]
    refine (SignalSpacing.bound (h _ hi') (h _ hj) (fun hn => hji (hi hj hi' hn.symm))
      (Nat.cast_pos.mpr hp) hPX m).trans_eq ?_
    ring
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq' E i,if_pos hi',← Finset.mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ha (by positivity :
    0 ≤ (P:ℝ)*X/2)).trans_eq (by ring))

theorem bound (hH : 0 < H) (hp : 0 < P) (hPX : 2*Real.log X ≤ (P:ℝ))
    (h : ∀ i ∈ E, n i ∈ Finset.Icc 1 X) (hi : Set.InjOn n E) (m : ℕ) (c : α → ℂ) :
    (∑ k ∈ freq m, ‖∑ i ∈ E, c i * rot P H k (n i)‖^2) ≤
      (2*(m:ℝ)+1 + (P:ℝ)*X*(1+Real.log X)) * ∑ i ∈ E, ‖c i‖^2 := by
  let F (i : α) (k : ℤ) := rot P H k (n i)
  have he (i j : α) : mat H P m (n i) (n j) = conj (mat H P m (n j) (n i)) := by
    simp only [mat,map_sum,map_mul,starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,SignalMatrix.energy E (freq m) c F]
  exact SignalMatrix.schur E c (fun i j => mat H P m (n i) (n j))
    (fun i _ j _ => by rw [he i j,Complex.norm_conj]) (row hH hp hPX h hi m)

end BPSW.SignalMean

#check @BPSW.SignalMean.kernel
#check @BPSW.SignalMean.row
#check @BPSW.SignalMean.bound
#print axioms BPSW.SignalMean.kernel
#print axioms BPSW.SignalMean.row
#print axioms BPSW.SignalMean.bound
