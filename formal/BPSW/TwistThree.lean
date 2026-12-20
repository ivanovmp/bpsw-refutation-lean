import BPSW.TwistSeries
import BPSW.TwistDisk

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistThree


open DirichletCharacter BPSW.SieveZero BPSW.TwistSeries BPSW.TwistDisk
variable {q : ℕ} [NeZero q] {a : ℝ}

theorem bridge (χ : DirichletCharacter ℂ q) (ha : 0 < a) (t : ℝ) :
    SieveZero.score (shift (LFunction χ) t) a = value (LFunction χ) a t := by
  apply TwistDisk.score
  refine differentiableAt_LFunction χ _ (.inl ?_)
  intro he
  have hz := congrArg Complex.re he
  simp [center,ha.ne'] at hz

private theorem trig (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4*z.re + (z^2).re := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply] at ht
  rw [pow_two,Complex.mul_re]
  nlinarith only [ht,sq_nonneg (1+z.re)]

theorem three (χ : DirichletCharacter ℂ q) (ha : 0 < a) (t : ℝ) :
    ∃ d : ℕ, ∃ _ : NeZero d, d ∣ q ∧ ∃ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive ∧
      3*SieveZero.score riemannZeta a +
      4*SieveZero.score (shift (LFunction χ) t) a +
      SieveZero.score (shift (LFunction ψ) (2*t)) a ≤ 0 := by
  let ψ := (χ^2).primitiveCharacter
  haveI : NeZero (χ^2).conductor := ⟨(χ^2).conductor_ne_zero⟩
  refine ⟨_,inferInstance,(χ^2).conductor_dvd_level,ψ,(χ^2).primitiveCharacter_isPrimitive,?_⟩
  rw [bridge χ ha,bridge ψ ha]
  have hh := (((SieveTwist.principal ha).mul_left (3:ℝ)).add
    ((series χ ha t).mul_left (4:ℝ))).add (series ψ ha (2*t))
  have ht (n : ℕ) :
      0 ≤ 3 + 4*(χ n * spin t n).re + (ψ n * spin (2*t) n).re := by
    by_cases hn : n.Coprime q
    · have he := (χ^2).primitiveCharacter_apply_of_isCoprime
        (Nat.isCoprime_iff_coprime.mpr hn)
      simp only [Int.cast_natCast,MulChar.pow_apply' _ two_ne_zero] at he
      unfold ψ
      rw [he,twice,← mul_pow]
      apply trig
      rw [norm_mul,norm_spin,mul_one]
      exact χ.norm_le_one _
    rw [χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime _ _).mp h)),zero_mul,Complex.zero_re]
    have hs : ‖ψ n * spin (2*t) n‖ ≤ 1 := by
      rw [norm_mul,norm_spin,mul_one]
      exact ψ.norm_le_one _
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans hs)).1]
  have he (n : ℕ) : 0 ≤ 3*SieveTwist.mass a n +
      4*(SieveTwist.mass a n * (χ n * spin t n).re) +
      SieveTwist.mass a n * (ψ n * spin (2*t) n).re := by
    linarith only [mul_nonneg (SieveTwist.nonneg ha n) (ht n)]
  linarith only [hh.nonneg he]

theorem exclude (χ : DirichletCharacter ℂ q) (ha : 0 < a) (t : ℝ)
    (hz : -(11/10) ≤ SieveZero.score riemannZeta a)
    (ht : Test (shift (LFunction χ) t) a)
    (hl : ∀ d : ℕ, ∀ [NeZero d], d ∣ q → ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
      -(21/100) ≤ SieveZero.score (shift (LFunction ψ) (2*t)) a) :
    ¬ Near (shift (LFunction χ) t) a := by
  obtain ⟨d,hd,hq,ψ,hψ,he⟩ := three χ ha t
  intro hn
  linarith only [he,hz,ht.zero hn,hl d hq ψ hψ]

end BPSW.TwistThree

#check @BPSW.TwistThree.bridge
#check @BPSW.TwistThree.three
#check @BPSW.TwistThree.exclude
#print axioms BPSW.TwistThree.bridge
#print axioms BPSW.TwistThree.three
#print axioms BPSW.TwistThree.exclude
