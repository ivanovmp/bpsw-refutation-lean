import BPSW.GramTelescoping
import BPSW.SignalPhase

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators

namespace BPSW.GramLow

private theorem log_bounds {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ Real.log (1+1/x) ∧ Real.log (1+1/x) ≤ 1/x := by
  have hp : 0 < 1+1/x := by positivity
  have hq : 0 < x+1 := by positivity
  have hi : (1+1/x)⁻¹ = 1-1/(x+1) := by
    field_simp [hx.ne', hp.ne', hq.ne']
    ring
  have hlow := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, hi] at hlow
  have hhi := Real.log_le_sub_one_of_pos hp
  exact ⟨by linarith only [hlow], by linarith only [hhi]⟩

theorem bound {u P V : ℕ} (hu : 0 < u) (hp : 2 ≤ P) (hv : u^3 < V) :
    ‖∑ v ∈ Finset.Ioc V (2*V), SignalPhase.rot P V (u:ℤ) v‖ ≤ (V:ℝ)*(6*(P:ℝ)/u) := by
  have hu₃ : u ≤ u^3 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hu (by decide : 1 ≤ 3))
  have huV : (u:ℝ) ≤ V := by exact_mod_cast (hu₃.trans hv.le)
  have hP : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hV : (0:ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have huR : (0:ℝ) < u := by exact_mod_cast hu
  let δ : ℝ := ((u:ℝ)/P) * (1/(3*(V:ℝ)))
  let t (n : ℕ) : ℝ := ((u:ℝ)/P) * Real.log (1+1/(n:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnV (n : ℕ) (hn : n ∈ Finset.Ioc V (2*V)) : (V:ℝ) ≤ n := by
    exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
  have hnp (n : ℕ) (hn : n ∈ Finset.Ioc V (2*V)) : (0:ℝ) < n := hV.trans_le (hnV n hn)
  have hphase (n : ℕ) (hn : n ∈ Finset.Ioc V (2*V)) :
      SignalPhase.rot P V (u:ℤ) (n+1) = SignalPhase.rot P V (u:ℤ) n * ArcNode.e (t n) := by
    have hn₀ := hnp n hn
    have he : (↑(n+1:ℕ):ℝ)/V = ((n:ℝ)/V)*(1+1/(n:ℝ)) := by
      push_cast
      field_simp [hn₀.ne', hV.ne']
    have hlog : Real.log ((↑(n+1:ℕ):ℝ)/V) =
        Real.log ((n:ℝ)/V) + Real.log (1+1/(n:ℝ)) := by
      rw [he, Real.log_mul (by positivity) (by positivity)]
    unfold SignalPhase.rot
    rw [← ArcSmooth.e_add]
    congr 1
    rw [hlog, Int.cast_natCast, add_div, add_mul]
    unfold t
    ring
  have ht (n : ℕ) (hn : n ∈ Finset.Ioc V (2*V)) : δ ≤ t n ∧ t n ≤ 1/2 := by
    have hn₀ := hnp n hn
    have hn' : (n:ℝ)+1 ≤ 3*(V:ℝ) := by
      have hh := (Finset.mem_Ioc.mp hn).2
      have hv₀ : 0 < V := by omega
      exact_mod_cast (show n+1 ≤ 3*V by omega)
    obtain ⟨hloglo, hloghi⟩ := log_bounds hn₀
    constructor
    · exact mul_le_mul_of_nonneg_left
        ((one_div_le_one_div_of_le (by positivity) hn').trans hloglo) (by positivity)
    · calc
        t n ≤ ((u:ℝ)/P)*(1/(n:ℝ)) := mul_le_mul_of_nonneg_left hloghi (by positivity)
        _ ≤ ((V:ℝ)/P)*(1/(V:ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right huV hP.le)
            (one_div_le_one_div_of_le hV (hnV n hn)) (by positivity) (by positivity)
        _ = 1/(P:ℝ) := by field_simp [hP.ne', hV.ne']
        _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have hanti : AntitoneOn t (↑(Finset.Ioc V (2*V)) : Set ℕ) := by
    intro i hi j _ hij
    have hi₀ := hnp i hi
    have hh := one_div_le_one_div_of_le hi₀ (show (i:ℝ) ≤ j by exact_mod_cast hij)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (add_le_add le_rfl hh)) (by positivity)
  have hsum := GramTelescoping.bound (SignalPhase.rot P V (u:ℤ)) t hδ
    (fun n _ => (SignalPhase.norm_rot P V (u:ℤ) n).le) hphase ht hanti
  calc
    _ ≤ 2/δ := hsum
    _ = _ := by
      unfold δ
      field_simp [huR.ne', hP.ne', hV.ne']
      ring

end BPSW.GramLow

#check @BPSW.GramLow.bound
#print axioms BPSW.GramLow.bound