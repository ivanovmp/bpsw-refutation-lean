import BPSW.CleanScale

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 920000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

namespace BPSW.CleanMaster

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

structure Check (a : CleanScale.Plan d v z) where
  rate : ℝ
  pos : 0 < rate
  le : rate ≤ 1
  thin : d.a*(2*d.G+1)/Z ≤ rate
  A : ℕ
  ha : 1 ≤ A
  hp : d.a*(2*d.G+1) ≤ A*rate
  K : ℕ
  j : ℕ
  u : ℕ
  hpow : X ^ j ≤ Z ^ u
  diag : X ^ K * j ^ j ≤ d.t ^ j
  B : ℕ
  h : ℕ
  s : ℕ
  gap : 12 * ((CleanNeeds.ceiling d * 1 * ((hi v)^2)^s) *
    (2^(2*j) * (1+2^u*A^K))) < a.t^(h*s)
  g : ℕ
  N : ℕ
  del : ℕ
  hq : 0 ≤ a.quota
  hB : 0 < B
  hD : d.K ≤ B
  hbin : (∑ i ∈ Finset.range (d.K + 1), B.choose i) < g
  hsmall : 4 * (a.t : ℝ) * (((h*s : ℕ) : ℝ) * a.e) ≤ d.t
  lower : (hi v : ℝ) * rate ^ a.k * ((N - 1 : ℕ) : ℝ) <
    (1/10 - ((h*s : ℕ) : ℝ) * rate / ((del + 1 : ℕ) : ℝ)) * a.quota
  need : B ^ h * g ≤ (B - d.K) ^ h * N
  count : (d.K : ℝ)+1 ≤ rate * (K+1:ℝ)
  room : d.target/8 + (↑(d.s+1 : ℕ) : ℝ) * (1 + (↑(d.D+1 : ℕ) : ℝ) * d.degree) +
    (d.m : ℝ) * d.degree + 1600 * (d.qmax : ℝ)^2 * (CleanScale.cap d * a.ζ) ≤
      d.target - 2*(d.target/8) - del * (d.degree : ℝ)

variable {a : CleanScale.Plan d v z} (b : Check a)

theorem rate (b : Check a) :
    (∑ i ∈ (pool w).S, (pool w).p i / b.rate) / ((b.K:ℝ)+1) ≤ 1/4 := by
  rw [← Finset.sum_div,div_div]
  have h := (rates w).count
  change (∑ i ∈ (pool w).S, (pool w).p i) / ((d.K:ℝ)+1) ≤ 1/4 at h
  exact (div_le_div_of_nonneg_left (Finset.sum_nonneg fun i hi => ((pool w).prob i hi).1)
    (by positivity) b.count).trans h

noncomputable def master (b : Check a) (f : HitPaid.Paid (pool w)) (hf : f.F.card = d.t) :
    HitPlan.Master f (R (primes v) z) (primes v) a.k a.t a.e a.quota where
  rate := b.rate
  pos := b.pos
  le := b.le
  thin := fun i h => ((pool w).hi i h).trans b.thin
  a := b.A
  ha := b.ha
  hp := by
    intro i hi
    rw [div_mul_eq_mul_div,div_le_iff₀ b.pos]
    exact (price w i hi).trans b.hp
  hw := (by decide : 2 ≤ 3).trans (w.u.ht.trans w.u.hz)
  K := b.K
  j := b.j
  u := b.u
  hpow := b.hpow
  diag := by rw [hf]; exact b.diag
  B := b.B
  h := b.h
  s := b.s
  Y := (hi v)^2
  hR := SieveRough.bounded z (CleanScale.positive v) (CleanScale.tags v)
  gap := lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (CutoffPaid.size w.q))))) b.gap
  g := b.g
  N := b.N
  del := b.del
  hq := b.hq
  hB := b.hB
  hD := b.hD
  hbin := b.hbin
  hsmall := by rw [hf]; exact b.hsmall
  lower := by
    have hc : (primes v).card ≤ hi v :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (pow_nonneg b.pos.le _))
      (Nat.cast_nonneg _)) b.lower
  need := b.need
  count := rate w b

theorem room (b : Check a) (f : HitPaid.Paid (pool w)) (hf : f.F.card = d.t) :
    HitPaid.Room f (d.target/8) a.ζ b.del := by
  have he : (pool w).R = d.target/8 := by
    change d.target / (family w).W.card * (family w).W.card / 8 = _
    have := Finset.card_pos.mpr (family w).nonempty
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [HitPaid.Room,he,CleanScale.cap_eq w f hf,mass w]
  exact b.room

end BPSW.CleanMaster

#check @BPSW.CleanMaster.rate
#check @BPSW.CleanMaster.master
#check @BPSW.CleanMaster.room
#print axioms BPSW.CleanMaster.rate
#print axioms BPSW.CleanMaster.master
#print axioms BPSW.CleanMaster.room
