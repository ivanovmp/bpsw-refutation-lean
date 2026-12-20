import BPSW.CleanScale

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 920000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

open BPSW.HitDesign BPSW.WordRange

namespace BPSW.CleanBand

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

structure Slice (d : Scalars X T Z U B H W) where
  lo : ℕ
  hi : ℕ
  L : ℕ
  q : ℕ
  e : ℕ
  h : ℕ
  j : ℕ
  F : ℝ
  pos : 0 < L
  top : (hi : ℝ) < (L : ℝ) ^ (d.m+1)
  hq : 0 < q
  max : q ≤ d.qmax
  small : 1000 * Real.log q ≤ Real.log X
  hf : F = ↑(Z ^ (e + 1) : ℕ)
  lower : 100 * Real.log 2 ≤ Real.log F / 3
  sep : 100 * Real.log X ≤ Real.log F
  cap : 23 * Real.log ((2 : ℝ) ^ j * F) / (10 * Real.log X) + 1 ≤ (X : ℝ) ^ (1 / 200 : ℝ)
  big : (↑(X ^ (d.K + d.K) : ℕ) : ℝ) ≤ 2 ^ j * F

variable (b : Slice d)

noncomputable def band : Band (population (pool w)) :=
  ⟨b.lo,b.hi,b.L,b.q,b.e,b.h,b.j,b.F,b.pos,b.top,b.hq,b.max,b.small,b.hf,
    b.lower,b.sep,b.cap,b.big⟩

noncomputable def charge (b : Slice d) (r : ℝ) : ℝ :=
  8 ^ (2 * (d.s + 1)) * (↑((b.L ^ 2) ^ ((d.s+1)*(d.D+1)) : ℕ) : ℝ) *
    (r * (((b.hi : ℝ) ^ 2) ^ 3 * (2 : ℝ) ^ (d.K + d.K)) * (4 / (b.q : ℝ)) ^ d.s +
    (2 ^ d.K * (d.a*(2*d.G+1)/Z) ^ (b.h + 1) + r * (b.q * (↑(b.j+1 : ℕ) : ℝ)) *
      b.F ^ (-68 / 100 : ℝ)))

theorem cost_le : cost (band w b) ≤ charge b (CleanNeeds.ceiling d) := by
  letI : NeZero (modulusD (family w)) := ⟨(PaidModulus.positive _).ne'⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr
    ((MasterDraw.char_bound (modulusD (family w))).trans (CutoffPaid.size w.q))
  have aux {a c : ℝ} (h : a ≤ c) : charge b a ≤ charge b c := by
    have hf : 0 ≤ b.F := by rw [b.hf]; positivity
    unfold charge
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (by positivity)) (Real.rpow_nonneg hf _)))) (by positivity)
  exact aux hh

structure Cover (a : CleanScale.Plan d v z) (C : HitTorsion.Control d.V) where
  κ : Type
  [fk : Fintype κ]
  f : κ → Slice d
  spans : ∀ i : ℕ, a.L < i → i ≤ a.H → ∃ k, (f k).lo < i ∧ i ≤ (f k).hi
  room : ∀ i j, 0 < j → j < (f i).q →
    (f i).L^((d.s+1)*(d.D+1))*X^(f i).h*C.cap j*X^(f i).e ≤ (f i).lo
  fee : (∑ i, Real.sqrt (charge (f i) (CleanNeeds.ceiling d))) ≤ 1/100

attribute [instance] Cover.fk

variable {a : CleanScale.Plan d v z} {C : HitTorsion.Control d.V} (g : Cover a C)

theorem fee :
    (∑ i, Real.sqrt (cost (band w (g.f i)))) ≤ 1/100 :=
  (Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt (cost_le w (g.f i))).trans g.fee

end BPSW.CleanBand

#check @BPSW.CleanBand.band
#check @BPSW.CleanBand.cost_le
#check @BPSW.CleanBand.fee
#print axioms BPSW.CleanBand.band
#print axioms BPSW.CleanBand.cost_le
#print axioms BPSW.CleanBand.fee
