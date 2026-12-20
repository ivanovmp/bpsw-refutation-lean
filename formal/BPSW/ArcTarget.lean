import BPSW.ArcTotal
import BPSW.ArcBudget
import BPSW.ArcParameters
import BPSW.ArcModulus

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcTarget


open BPSW.ArcBox BPSW.ArcData BPSW.ArcError BPSW.ArcNodes BPSW.ArcSpectrum
open BPSW.ArcNode BPSW.ArcGrid BPSW.ArcSums

noncomputable def power (G : ℕ) [NeZero G] (Y L P m : ℕ) (A S T : Finset ℕ)
    (D B : ℕ → ℝ) (z : ℕ × ℕ) (r : ℤ) : ℝ :=
  if h : z.1 = 0 then 0 else
    letI : NeZero z.1 := ⟨h⟩
    ∑ k ∈ freq m, ‖signal P (box A S T) (coeff G z.1 z.2 r D B) (logPt Y L) k‖ ^ 2

def Goal (G : ℕ) [NeZero G] (b Y L P m : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  (∑ z ∈ centers (b^64), ∑ r ∈ offsets (width G (b^64) Y),
    power G Y L P m A S T D B z r) ≤ (G:ℝ)*P*(L:ℝ)^2*Y/(112*(b:ℝ)^10)

theorem bound {G b X Y L P m : ℕ} [NeZero G]
    {A S T : Finset ℕ} {D B : ℕ → ℝ}
    (d : Cell b X Y L A S T D B) (hb : 32 ≤ b) (hbig : 8*b^288 ≤ X)
    (hP : P = 100*(b+1)) (hm : m = P*X*b^288)
    (hlx : L ≤ X) (hyx : Y ≤ X) (hy : 40960*b^214 ≤ Y)
    (hfac : (b^64).factorial ∣ G) (hcut : 4*(b^64)^2*b^64 < Y) (hg : Y ≤ G)
    (hs : Goal G b Y L P m A S T D B) :
    ‖total (major (b^64) (b^64) Y G) Y (A ×ˢ A) S T D B‖ ≤ (L:ℝ)*Y/(b:ℝ)^10 / 8 := by
  let M := 4*m
  have hp : 18 ≤ (P:ℝ) := by exact_mod_cast (show 18 ≤ P by omega)
  have hP' : 0 < P := by omega
  have hb' : 0 < b := d.hb
  have hx : 0 < X := d.hl.trans_le hlx
  have hm' : 0 < m := by rw [hm]; positivity
  have hM : 0 < M := by unfold M; positivity
  letI : NeZero M := ⟨hM.ne'⟩
  have hpm : (P:ℝ)*L ≤ M := by
    have hu := (Nat.mul_le_mul_left P hlx).trans (Nat.le_mul_of_pos_right _ (show 0 < b^288 by positivity))
    exact_mod_cast (show P*L ≤ M by omega)
  obtain ⟨_,hlog,hmu⟩ := ArcParameters.bound hb d.hx hbig hP hm (rfl : M = 4*m)
    d.hl hlx d.hY hyx
  have hn : 0 ≤ mu P M := by
    have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hM)
    unfold mu
    positivity
  rw [ArcBox.rational hfac hcut]
  let F (z : ℕ × ℕ) (r : ℤ) := node Y (box A S T) D B (ArcLift.addr G (z,r))
  have hg' := NeZero.pos G
  have hl' := d.hl
  have hy' := d.hY
  refine ArcTotal.budget F (power G Y L P m A S T D B) (Nat.cast_pos.mpr hg')
    (Nat.cast_pos.mpr hb') (Nat.cast_pos.mpr d.hl) (Nat.cast_pos.mpr d.hY) (Nat.cast_pos.mpr hP')
    (ArcTotal.card hg' d.hb hg hfac hcut) ?_ hs
  rintro ⟨q,c⟩ hqc r hr
  obtain ⟨hq0,hq⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hqc).1).1
  change 1 ≤ q at hq0
  letI : NeZero q := ⟨by omega⟩
  have hdiv : q ∣ G := (Nat.dvd_factorial hq0 hq).trans hfac
  have ht := ArcModulus.offset d.hY hr
  rw [Nat.cast_pow] at ht
  simp only [power,NeZero.ne q,↓reduceDIte]
  exact (ArcSmoothed.bound c r d hm' (rfl : M = 4*m) hp hpm hdiv).trans
    (add_le_add (ArcBudget.bound hb hy hn hmu hlog ht) le_rfl)

end BPSW.ArcTarget

#check @BPSW.ArcTarget.bound
#print axioms BPSW.ArcTarget.bound
