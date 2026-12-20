import BPSW.GramRight
import BPSW.SignalHarmonic

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramKernel


open scoped ComplexConjugate
open BPSW.SignalPhase BPSW.ArcNode BPSW.ArcSmooth BPSW.ArcGrid BPSW.GramRight

theorem conj_e (t : ℝ) : conj (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  ring

theorem kernel (P V : ℕ) (k l : ℤ) :
    ‖mat P V k l‖ = ‖∑ v ∈ Finset.Ioc V (2*V), rot P V (↑(k-l).natAbs) v‖ := by
  have he (v : ℕ) : rot P V k v * conj (rot P V l v) = rot P V (k-l) v := by
    unfold rot
    rw [conj_e,← e_add,Int.cast_sub]
    congr 1
    ring
  simp only [mat,he]
  rcases le_total l k with h | h
  · rw [show (↑(k-l).natAbs:ℤ) = k-l by omega]
  rw [show (↑(k-l).natAbs:ℤ) = -(k-l) by omega,← Complex.norm_conj
    (∑ v ∈ Finset.Ioc V (2*V), rot P V (k-l) v)]
  simp only [map_sum,rot,conj_e,Int.cast_neg,mul_neg]

theorem harmonic {m : ℕ} {E : Finset ℤ} (h : E ⊆ freq m) (k : ℤ) (hk : k ∈ E) :
    (∑ l ∈ E, 1/((k-l).natAbs:ℝ)) ≤ 2*(1+Real.log (2*m+1:ℕ)) := by
  let f (l : ℤ) := (l + m + 1).toNat
  have hf (l : ℤ) (hl : l ∈ E) : -(m:ℤ) ≤ l ∧ l ≤ m := Finset.mem_Icc.mp (h hl)
  have hi : Set.InjOn f (E : Set ℤ) := by
    intro a ha b hb he
    have := hf a ha
    have := hf b hb
    unfold f at he
    omega
  have hu : E.image f ⊆ Finset.Icc 1 (2*m+1) := by
    refine Finset.image_subset_iff.mpr fun l hl => Finset.mem_Icc.mpr ?_
    have := hf l hl
    unfold f
    constructor <;> omega
  have hh := SignalHarmonic.bound hu (Finset.mem_image_of_mem f hk)
  rw [Finset.sum_image hi] at hh
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun l hl => ?_
  have he : (k-l) = (f k:ℤ) - f l := by
    have := hf k hk
    have := hf l hl
    unfold f
    omega
  rw [he]
  simp

end BPSW.GramKernel

#check @BPSW.GramKernel.conj_e
#check @BPSW.GramKernel.kernel
#check @BPSW.GramKernel.harmonic
#print axioms BPSW.GramKernel.conj_e
#print axioms BPSW.GramKernel.kernel
#print axioms BPSW.GramKernel.harmonic
