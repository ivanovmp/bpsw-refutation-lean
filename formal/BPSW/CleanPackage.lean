import BPSW.CleanBand
import BPSW.CleanMaster

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 920000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

namespace BPSW.CleanPackage

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

structure Test (d : Scalars X T Z U B H W) (s : Menu J) (A V v j : ℕ) (i : Fin J) where
  z : ℕ
  plan : CleanScale.Plan d v z
  atIndex : CleanScale.At plan s V i
  C : HitTorsion.Control d.V
  bands : CleanBand.Cover plan C
  master : CleanMaster.Check plan
  c : ℕ
  hc : CleanNeeds.limit s A i ≤ c
  bounds : CleanNeeds.Bounds d v j z plan.L (plan.lists+plan.loss) c
  window : ℕ
  lt : plan.m < plan.j
  max : plan.j ≤ d.qmax
  small : 1000 * Real.log plan.j ≤ Real.log X
  lower : 100 * Real.log 2 ≤ Real.log z / 3
  sep : 100 * Real.log X ≤ Real.log z
  cover : 23 * Real.log ((2:ℝ)^window * z) / (10 * Real.log X) + 1 ≤ (X:ℝ)^(1/200:ℝ)
  big : (hi v:ℝ)^4 ≤ 2^window * z
  loss : SieveMixBuild.price C (CleanNeeds.ceiling d) d.K plan.L plan.H
    plan.m plan.j d.s (hi v) plan.width z window ≤ plan.loss

variable (b : Test d s A V v j w.q.k)

theorem mixed :
    SieveMixBuild.price b.C (modulusD (family w)) (pool w).K b.plan.L b.plan.H
      b.plan.m b.plan.j (pool w).s (hi v) b.plan.width b.z b.window ≤ b.plan.loss := by
  refine le_trans ?_ b.loss
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ?_) (Real.sqrt_nonneg _)
  exact Nat.mul_le_mul_right _ (CutoffPaid.size w.q)

include w b in
theorem package (hv : 0 < v) (ht : lo v ≤ (primes v).card*v^30) :
    Nonempty (SieveClosure.Package v j P) := by
  obtain ⟨f,hf⟩ := paid w
  have hn := (Nat.le_add_right _ _).trans (CleanNeeds.tags_count w b.bounds b.hc hv ht)
  letI : NeZero (modulusD (family w)) := ⟨(PaidModulus.positive _).ne'⟩
  refine ⟨{
    ι := ↥(family w).W
    κ := b.bands.κ
    d := modulusD (family w)
    G := pool w
    D := f
    m := b.plan.m
    J := b.plan.j
    L := b.plan.L
    H := b.plan.H
    k := b.plan.k
    t := b.plan.t
    V := d.V
    z := b.z
    c := b.c
    e := b.plan.e
    quota := b.plan.quota
    u := d.target/8
    s := CleanScale.scale w f hf b.plan b.atIndex b.bounds.hz hn
    rates := rates w
    C := b.C
    A := fun i => CleanBand.band w (b.bands.f i)
    M := CleanMaster.master w b.master f hf
    cover := b.bands.spans
    pureRoom := b.bands.room
    cutRoom := CleanMaster.room w b.master f hf
    pureFee := CleanBand.fee w b.bands
    needs := CleanNeeds.needs w b.bounds b.hc
    two := CutoffPool.two w.q w.ha
    div := dvd_mul_of_dvd_left (dvd_mul_right 60 (s.E w.q.k)) V
    B := b.plan.width
    n := b.window
    limits := ⟨b.bounds.hz,b.plan.hx,CleanScale.positive v,b.plan.rough,
      b.lt,b.max,b.small,b.lower,b.sep,b.cover,b.big⟩
    loss := mixed w b
  }⟩

end BPSW.CleanPackage

#check @BPSW.CleanPackage.mixed
#check @BPSW.CleanPackage.package
#print axioms BPSW.CleanPackage.mixed
#print axioms BPSW.CleanPackage.package
