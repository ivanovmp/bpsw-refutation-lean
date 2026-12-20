import BPSW.SieveEscape

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PageAdjacent


open BPSW.SievePage BPSW.SieveLandau Filter

def Good (v : ℕ) := ∀ i, ¬Exceptional (2^v) (scale (2^(v+1))) i

theorem enlarge {R T : ℕ} {a b : ℝ} {i : Family}
    (hr : R ≤ T) (ha : a ≤ b) (hi : Exceptional R a i) : Exceptional T b i := by
  obtain ⟨hl,hu,hp,hn,z,hz,he⟩ := hi
  exact ⟨hl,hu.trans hr,hp,hn,z,Metric.closedBall_subset_closedBall
    (div_le_div_of_nonneg_right ha (by norm_num)) hz,he⟩

theorem same {v : ℕ} {i k : Family}
    (h : Single (2^(v+1)) (scale (2^(v+1))))
    (hi : Exceptional (2^v) (scale (2^(v+1))) i)
    (hk : Exceptional (2^(v+1)) (scale (2^(v+1+1))) k) : i = k := by
  refine h.unique i k (enlarge (Nat.pow_le_pow_right (by decide) (Nat.le_succ v)) le_rfl hi)
    (enlarge le_rfl ?_ hk)
  have hl : 1 < (2:ℕ)^(v+1) := Nat.one_lt_two_pow (by omega)
  have hh : (2:ℕ)^(v+1) ≤ 2^(v+1+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hp := Real.log_pos (by exact_mod_cast hl : (1:ℝ) < ↑((2:ℕ)^(v+1)))
  exact one_div_le_one_div_of_le (by positivity : 0 < 20000 * Real.log (↑((2:ℕ)^(v+1))))
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.cast_le.mpr hh)) (by norm_num))

theorem frequent : ∃ᶠ v : ℕ in atTop, Good v := by
  obtain ⟨B,hB⟩ := page
  rw [frequently_atTop]
  intro m
  by_contra! h
  have bad (v : ℕ) (hv : m ≤ v) : ∃ i, Exceptional (2^v) (scale (2^(v+1))) i :=
    not_forall_not.mp (h v hv)
  let t := max m B
  obtain ⟨i,hi⟩ := bad t (le_max_left _ _)
  have allv (v : ℕ) (hv : t ≤ v) : Exceptional (2^v) (scale (2^(v+1))) i := by
    induction v, hv using Nat.le_induction with
    | base => exact hi
    | @succ v hv ih =>
      have hm := (le_max_left m B).trans hv
      have hb : B ≤ 2^(v+1) := ((le_max_right m B).trans hv).trans
        ((Nat.le_succ v).trans Nat.lt_two_pow_self.le)
      obtain ⟨k,hk⟩ := bad (v+1) (by omega)
      exact (same (hB _ hb).2 ih hk).symm ▸ hk
  obtain ⟨A,hA⟩ := SieveEscape.escape i.1
  let v := max A t
  have ha : A ≤ 2^(v+1) :=
    (le_max_left A t).trans ((Nat.le_succ v).trans Nat.lt_two_pow_self.le)
  exact (lt_irrefl i.1) (hA _ ha i (enlarge
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ v)) le_rfl (allv v (le_max_right _ _))))

end BPSW.PageAdjacent

#check @BPSW.PageAdjacent.enlarge
#check @BPSW.PageAdjacent.same
#check @BPSW.PageAdjacent.frequent
#print axioms BPSW.PageAdjacent.enlarge
#print axioms BPSW.PageAdjacent.same
#print axioms BPSW.PageAdjacent.frequent
