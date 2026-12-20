import BPSW.ArcBox
import BPSW.ArcCenter
import BPSW.ArcWave

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcNode


open BPSW.ArcBox
open scoped ComplexConjugate

noncomputable def e (z : ℝ) := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (z:ℂ))
noncomputable def K (lam w : ℝ) := if |w| ≤ 1 then e (lam*w) else 0
noncomputable def form {α : Type} (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (X lam : ℝ) :=
  ∑ x ∈ E, ∑ y ∈ E, f x * conj (f y) * K lam (X * (Real.exp (z x) - Real.exp (z y)))

noncomputable def logPt (Y X : ℕ) (x : Triple) := Real.log ((num x:ℝ) / (Y * (X:ℝ)))

variable {G q : ℕ} [NeZero G] [NeZero q]

noncomputable def coeff (G q : ℕ) [NeZero G] [NeZero q] (c : ℕ) (r : ℤ)
    (D B : ℕ → ℝ) (x : Triple) :=
  wt D B x * ZMod.stdAddChar ((c:ZMod q) * (val x:ZMod q)) *
    ZMod.stdAddChar ((r:ZMod G) * (-(x.1:ZMod G)))

theorem norm_coeff (c : ℕ) (r : ℤ) (D B : ℕ → ℝ) (x : Triple) :
    ‖coeff G q c r D B x‖ = |D x.2.1 * B x.2.2| := by
  simp only [coeff,wt,norm_mul,ArcOrtho.norm_char,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]

private theorem diff {M : ℕ} [NeZero M] (a b : ZMod M) :
    ZMod.stdAddChar (a-b) = ZMod.stdAddChar a * conj (ZMod.stdAddChar b) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]

theorem factor (hq : q ∣ G) (c : ℕ) (r : ℤ) (D B : ℕ → ℝ) (x y : Triple) :
    ZMod.stdAddChar (ArcLift.addr G ((q,c),r) * ((val x - val y:ℤ):ZMod G)) *
      (wt D B x * wt D B y) =
      coeff G q c r D B x * conj (coeff G q c r D B y) *
      ZMod.stdAddChar ((r:ZMod G) * (((num x:ℤ) - num y:ℤ):ZMod G)) := by
  rw [ArcCenter.address hq,Int.cast_sub,mul_sub,diff]
  have hr : (r:ZMod G) * ((val x - val y:ℤ):ZMod G) =
      ((r:ZMod G) * (-(x.1:ZMod G)) - (r:ZMod G) * (-(y.1:ZMod G))) +
        (r:ZMod G) * (((num x:ℤ) - num y:ℤ):ZMod G) := by
    unfold val
    push_cast
    ring
  rw [hr,AddChar.map_add_eq_mul,diff]
  simp only [coeff,wt,map_mul,Complex.conj_ofReal]
  ring

theorem identity {Y X : ℕ} (hY : 0 < Y) (hX : 0 < X) (hq : q ∣ G)
    (c : ℕ) (r : ℤ) (D B : ℕ → ℝ) (E : Finset Triple) (hp : ∀ x ∈ E, 0 < num x) :
    node Y E D B (ArcLift.addr G ((q,c),r)) =
      form E (coeff G q c r D B) (logPt Y X) X ((Y:ℝ)*r/G) := by
  have he (x : Triple) (hx : x ∈ E) :
      Real.exp (logPt Y X x) = (num x:ℝ) / (Y * (X:ℝ)) :=
    Real.exp_log (by have := hp x hx; positivity)
  unfold node form
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  have hxy : (X:ℝ) * ((num x:ℝ) / (Y * (X:ℝ)) - (num y:ℝ) / (Y * (X:ℝ))) =
      ((num x:ℝ) - num y) / Y := by field_simp
  have htest : |((num x:ℝ) - num y) / Y| ≤ 1 ↔ |(num x:ℤ) - num y| ≤ (Y:ℤ) := by
    rw [abs_div,abs_of_pos (Nat.cast_pos.mpr hY : (0:ℝ) < Y),div_le_iff₀ (Nat.cast_pos.mpr hY : (0:ℝ) < Y),one_mul]
    norm_cast
  simp only [he x hx,he y hy,hxy,K,htest]
  split
  · rw [factor hq,ArcWave.eq_exp,e]
    congr 2
    push_cast
    have hn : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    field_simp [hn]
  · rw [mul_zero]

end BPSW.ArcNode

#check @BPSW.ArcNode.norm_coeff
#check @BPSW.ArcNode.factor
#check @BPSW.ArcNode.identity
#print axioms BPSW.ArcNode.norm_coeff
#print axioms BPSW.ArcNode.factor
#print axioms BPSW.ArcNode.identity
