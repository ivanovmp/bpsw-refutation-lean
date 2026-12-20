import BPSW.TwistPrice
import BPSW.TwistBudget
import BPSW.TwistStrip
import BPSW.PageRoot

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistReady


open Filter BPSW.TwistPrice BPSW.TwistRange BPSW.SlotCut BPSW.BoxDyadic

theorem eventual {D : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      2 ≤ b ∧ 2 ≤ Real.log b ∧ (radius D b)^2*b ≤ 1 ∧ 5*radius D b ≤ ε ∧
      Params (scale D b) (radius D b) (fee b) ((b:ℝ)^2) := by
  obtain ⟨η,hη,ha⟩ := SievePage.small
  let A := min η ε
  have hp : 0 < A := lt_min hη hε
  obtain ⟨n,hn⟩ := exists_nat_gt (25/A^2)
  filter_upwards [TwistBudget.eventual D hD,eventually_ge_atTop (n+2)] with b hb hn'
  obtain ⟨hl,hr⟩ := hb
  have ht : 2 ≤ b := by omega
  have hi : 25 < A^2*b := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (hn.trans_le (Nat.cast_le.mpr (by omega)))
  have hh := tiny hp hi (show (radius D b)^2*b ≤ 1 from hr)
  have he := hh.trans_le (min_le_left η ε)
  have ha' : 0 < scale D b := mul_pos (by norm_num) (size hD ht hl).1
  have hg := (size hD ht hl).2.1
  exact ⟨ht,hl,hr,hh.le.trans (min_le_right η ε),disk hD ht hl
    (ha _ ha' (by linarith)) (ha _ (by positivity) (by linarith))⟩

theorem free {D s m : ℕ} (hD : 1 ≤ D) (hg : PageRoot.Good s m)
    (hb : 2 ≤ bits s m) (hl : 2 ≤ Real.log (bits s m))
    (hr : (radius D (bits s m))^2*(bits s m:ℝ) ≤ 1)
    (hw : (bits s m)^64 ≤ W s m) :
    TwistStrip.Free ((bits s m)^64) (scale D (bits s m)) := by
  let v := index s m
  have hv : 0 < v := (root s m 1).mpr (by norm_num; omega)
  have hv' : (v:ℝ)^4 ≤ bits s m := by exact_mod_cast ((root s m v).mp le_rfl)
  have hsq : (radius D (bits s m)*(v:ℝ)^2)^2 ≤ 1 := by
    rw [mul_pow,← pow_mul]
    exact (mul_le_mul_of_nonneg_left hv' (sq_nonneg _)).trans hr
  have he : 101*scale D (bits s m) ≤ 1/(v:ℝ)^2 := by
    refine (size hD hb hl).2.1.le.trans ?_
    rw [le_div_iff₀ (by positivity)]
    exact le_of_sq_le_sq (by simpa using hsq) zero_le_one
  intro i hi
  exact hg i (PageAdjacent.enlarge hw he hi)

end BPSW.TwistReady

#check @BPSW.TwistReady.eventual
#check @BPSW.TwistReady.free
#print axioms BPSW.TwistReady.eventual
#print axioms BPSW.TwistReady.free
