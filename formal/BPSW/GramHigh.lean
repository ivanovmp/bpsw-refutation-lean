import BPSW.GramLog
import BPSW.DiffIterate
import BPSW.GramScales
import BPSW.GramLength

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramHigh


open BPSW.SignalPhase

theorem bound {P V M Q j u : ℕ} (hj : 2 ≤ j) (hq : 64 ≤ Q)
    (hp : 2 ≤ P) (hpq : P ≤ Q) (hjq : 2*j.factorial ≤ Q)
    (hV : Q^(32*j) ≤ V) (hu : V ≤ u^3) (hu' : u ≤ V^j)
    (hm : 0 < M) (hM : (4*M)^(2^j) ≤ Q) :
    ‖∑ v ∈ Finset.Ioc V (2*V), rot P V (u:ℤ) v‖ ≤ (V:ℝ)/M := by
  obtain ⟨L,hL,hLV,hl,hr⟩ := GramLength.exists_length hj (by omega) hV hu hu'
  have hQ : 0 < Q := by omega
  have hP : 0 < P := by omega
  have hv : 0 < V := by omega
  have hU : 0 < u := Nat.pos_of_ne_zero fun hz => by subst u; simp at hu; omega
  have hjf := Nat.factorial_pos j
  let a := (j.factorial:ℝ)*u/((P:ℝ)*(3*(V:ℝ))^(j+1))
  let b := (j.factorial:ℝ)*u/((P:ℝ)*(V:ℝ)^(j+1))
  let f (x : ℝ) := Real.log (x/V)/P*u
  let g (i : ℕ) (x : ℝ) := (i.factorial:ℝ)*u/((P:ℝ)*x^(i+1))
  have hc : DiffChain.Chain V (2*V) j a b f g := by
    refine ⟨fun x hx => GramLog.first ((Nat.cast_pos.mpr hv).trans_le hx.1) hP hv u,
      fun i _ x hx => GramLog.slope i ((Nat.cast_pos.mpr hv).trans_le hx.1) P u hP,
      GramLog.envelope hv hP u j⟩
  have hlo : 2*(Q:ℝ) ≤ V*((↑(L/Q:ℕ):ℝ)^j*a) := by
    unfold a
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast GramScales.lower hj hq hpq hL hl
  have hhi : 2*((L:ℝ)^j*b) ≤ 1 := by
    unfold b
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast GramScales.upper hj hQ hP hjq hV hr

  have he := DiffIterate.bound (t := 4*(M:ℝ)) le_rfl hQ (Nat.div_pos hL hQ)
    (Nat.mul_div_le L Q) hLV (by exact_mod_cast (show 1 ≤ 4*M by omega))
    (by exact_mod_cast hM) (by unfold a; positivity) (by unfold b; positivity) hlo hhi hc
  simp only [rot,Int.cast_natCast]
  exact he.trans_eq (by field_simp)

end BPSW.GramHigh

#check @BPSW.GramHigh.bound
#print axioms BPSW.GramHigh.bound
