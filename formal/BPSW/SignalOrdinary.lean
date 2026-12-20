import BPSW.SignalMean
import BPSW.SignalPrice
import BPSW.ArcData

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalOrdinary


open BPSW.SignalPhase BPSW.ArcGrid BPSW.ArcData BPSW.PairFiber

variable {q : ℕ} [NeZero q] {S T A : Finset ℕ} {D B : ℕ → ℝ} {Y b X W P m : ℕ}

noncomputable def coef (S T : Finset ℕ) (D B : ℕ → ℝ) (c : ℕ) (z : ZMod q) (l : ℕ) :=
  (↑(F S T D B 1 l):ℂ) * twist c z (↑(1+l:ℕ))

theorem fold (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X)
    (D B : ℕ → ℝ) (c P W : ℕ) (z : ZMod q) (k : ℤ) :
    long c P W S T D B z k = (∑ l ∈ Finset.Icc 1 X, coef S T D B c z l *
      rot P W k (1+l)) / (W:ℂ) := by
  let g (n : ℕ) := twist c z (n:ZMod q) * rot P W k n
  unfold long
  congr 1
  refine Eq.trans ?_ ((ArcFold.sum D B g h).trans ?_)
  · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by unfold g; ring
  exact Finset.sum_congr rfl fun l _ => by unfold coef g; ring

theorem bound (d : Cell b X Y W A S T D B) (hb : 32 ≤ b) (hP : P = 100*(b+1))
    (hm : m = P*X*b^288) (c : ℕ) (z : ZMod q) :
    (∑ k ∈ freq m, ‖long c P W S T D B z k‖^2) ≤ (P:ℝ)*6000*(b:ℝ)^300 := by
  obtain ⟨hl,hh⟩ := SignalPrice.bound hb d.hx d.hl d.hL hP hm
  obtain ⟨R,hr,hst⟩ := d.short
  have he : (∑ l ∈ Finset.Icc 1 X, ‖coef S T D B c z l‖^2) ≤ 128*(W:ℝ)*(b:ℝ)^12 := by
    simp only [coef,twist,norm_mul,ArcOrtho.norm_char,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rcases hst with hs|ht
    · exact ArcWeight.mass d.hb d.hx d.hL hs d.hd hr
    simp_rw [PairFiber.swap S T D B 1]
    exact ArcWeight.mass d.hb d.hx d.hL ht (fun v hv u hu => by rw [mul_comm]; exact d.hd u hu v hv) hr
  have hn : 0 < X := by rw [d.hx]; positivity
  have hp : 0 < P := by omega
  have hw := d.hl
  have hm' := SignalMean.bound (n := fun l => 1+l) (E := Finset.Icc 1 X)
    d.hl hp hl (fun l h => by have := Finset.mem_Icc.mp h; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    (fun _ _ _ _ h => Nat.add_left_cancel h) m (coef S T D B c z)
  have hlo : 0 ≤ Real.log (↑(2*X:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*X by omega))
  simp only [fold d.hu,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div]
  exact (div_le_div_of_nonneg_right (hm'.trans (mul_le_mul_of_nonneg_left he
    (by positivity))) (sq_nonneg _)).trans hh

end BPSW.SignalOrdinary

#check @BPSW.SignalOrdinary.fold
#check @BPSW.SignalOrdinary.bound
#print axioms BPSW.SignalOrdinary.fold
#print axioms BPSW.SignalOrdinary.bound
