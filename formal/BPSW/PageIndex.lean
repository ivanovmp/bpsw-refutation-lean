import BPSW.SlotCut

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.PageIndex

theorem realize {s : ℕ} (hs : 100 ≤ s) (m₀ v : ℕ) (hv : (24*s*s)*(m₀+1) ≤ v) :
    ∃ m : ℕ, m₀ ≤ m ∧ SlotCut.index s m = v := by
  let k := 24*s*s
  let m := v^4/k+1
  have hs₀ : 0 < s := by omega
  have hk : 0 < k := by dsimp [k]; positivity
  change k*(m₀+1) ≤ v at hv
  have hkv : k ≤ v := (Nat.le_mul_of_pos_right _ (Nat.succ_pos m₀)).trans hv
  have hv₀ : 0 < v := hk.trans_le hkv
  have hvpow : v ≤ v^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hv₀ (by decide : 1 ≤ 4))
  have hm₀ : m₀+1 ≤ v^4/k := (Nat.le_div_iff_mul_le hk).mpr
    (by simpa only [mul_comm (m₀+1) k] using hv.trans hvpow)
  have hlo : v^4 ≤ BoxDyadic.bits s m := by
    have hh := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (v^4/k))
    change v^4 < m*k at hh
    change v^4 ≤ k*m
    simpa only [mul_comm k m] using hh.le
  have hgap : v^4+v < (v+1)^4 := calc
    _ < v^4+(4*v^3+6*v^2+4*v+1) := Nat.add_lt_add_left (by omega) _
    _ = _ := by ring
  have hhi : BoxDyadic.bits s m < (v+1)^4 := calc
    _ = v^4/k*k+k := by
      change k*(v^4/k+1) = v^4/k*k+k
      ring
    _ ≤ v^4+k := Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
    _ ≤ v^4+v := Nat.add_le_add le_rfl hkv
    _ < _ := hgap
  refine ⟨m, by dsimp [m]; omega, le_antisymm ?_ ((SlotCut.root s m v).mpr hlo)⟩
  apply Nat.le_of_lt_succ
  exact lt_of_not_ge (fun h => (not_le_of_gt hhi) ((SlotCut.root s m (v+1)).mp h))

end BPSW.PageIndex

#check @BPSW.PageIndex.realize
#print axioms BPSW.PageIndex.realize