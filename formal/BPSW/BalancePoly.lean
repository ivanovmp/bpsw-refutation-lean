import BPSW.BalanceTerms
import BPSW.BalanceMoments
import BPSW.BalancePack
import BPSW.BalanceMass

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.BalancePoly


open BPSW.BalanceWave BPSW.ShortJoin BPSW.MasterCrt BPSW.ShortPair BPSW.BalancePack
open BPSW.PrimeModel BPSW.BalanceStrip BPSW.BalanceMass DirichletCharacter

variable {b D q v w M : ℕ} [NeZero q] (a : Pack (PrimeMask.mask 1 w) M w)
  {χ : DirichletCharacter ℂ q}

noncomputable def A (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  BalanceWave.poly a.U χ z / (eval a.U inv:ℂ)

private theorem primes (F) (hF : F ∈ a.U) : Primes F :=
  fun i hi => PrimeMask.prime 1 w i (a.iu F hF hi)

theorem eval_one (hχ : χ.IsPrimitive) (he : χ = 1) :
    BalanceWave.poly a.U χ 1 = (eval a.U inv:ℂ) := by
  have hq : q = 1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp he)
  subst q
  rw [BalanceWave.poly,eval,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hd : 0 < modulus F := Finset.prod_pos fun i hi => (primes a F hF i hi).pos
  have ht : (∏ i ∈ F, inv i) = 1/(modulus F:ℝ) := by
    change (∏ i ∈ F, 1/(i:ℝ)) = _
    rw [Finset.prod_div_distrib,Finset.prod_const_one,modulus,Nat.cast_prod]
  rw [Finset.prod_neg,ht,wave,if_neg hd.ne',Subsingleton.eq_one (modulus F:ZMod 1),
    map_one,one_mul,neg_one_mul,Complex.exp_neg,← Complex.ofReal_exp,
    Real.exp_log (by positivity)]
  push_cast
  ring

theorem expands (χ : DirichletCharacter ℂ q) :
    Expands χ (smooth a) (A a χ) := by
  intro z hz
  have h := (BalanceWave.finite χ (primes a) hz).mul_right (eval a.U inv:ℂ)⁻¹
  rw [show A a χ z * LFunction χ z =
    BalanceWave.poly a.U χ z * LFunction χ z * (eval a.U inv:ℂ)⁻¹ by unfold A; ring]
  refine h.congr_fun ?_
  intro n
  unfold smooth
  rw [Complex.ofReal_div]
  ring

theorem poly (hχ : χ.IsPrimitive) (ha : ShortRange.Valid a) (hw : 1 < w)
    (hv : 10^6 ≤ v) (hb : v^4 ≤ b) (hw' : w = 2^v)
    (hd : 0 ≤ TwistPrice.width D b)
    (hm : 2*TwistPrice.width D b*Real.log M ≤ Real.log 2) :
    Poly D b χ (A a χ) := by
  have hV := (SlotEuler.upper hw).1
  have hl := lower a ha
  have hQ := hV.trans_le hl
  have hQ' : (eval a.U inv:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  obtain ⟨_,h₁,h₂⟩ := BalanceMoments.bounds a hv hb hw'
  have hu {x Y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ Y) (hy : Y/MassClass.V w ≤ (b:ℝ)) :
      x / ‖(eval a.U inv:ℂ)‖ ≤ (b:ℝ) := by
    rw [Complex.norm_real,Real.norm_of_nonneg hQ.le]
    exact (div_le_div_of_nonneg_left hx hV hl).trans
      ((div_le_div_of_nonneg_right hxy hV.le).trans hy)
  have he (z : ℂ) := (BalanceTerms.diff (χ:=χ) (z:=z) (primes a)).div_const (eval a.U inv:ℂ)
  have hf : Differentiable ℂ (A a χ) := fun z => (he z).differentiableAt
  refine ⟨hf,fun h => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · rw [A,eval_one a hχ h,div_self hQ']
  · rw [A,norm_div]
    exact hu (norm_nonneg _) (BalanceTerms.bound (primes a) a.lu hd hm hz).1 h₁
  refine BalanceTerms.slope hf (fun z hz => ?_) hz
  change ‖deriv (fun y => BalanceWave.poly a.U χ y / (eval a.U inv:ℂ)) z‖ ≤ _
  rw [(he z).deriv,← (BalanceTerms.diff (χ:=χ) (z:=z) (primes a)).deriv,norm_div]
  exact hu (norm_nonneg _) (BalanceTerms.bound (primes a) a.lu hd hm hz).2 h₂

end BPSW.BalancePoly

#check @BPSW.BalancePoly.eval_one
#check @BPSW.BalancePoly.expands
#check @BPSW.BalancePoly.poly
#print axioms BPSW.BalancePoly.eval_one
#print axioms BPSW.BalancePoly.expands
#print axioms BPSW.BalancePoly.poly
