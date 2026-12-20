import BPSW.PrimeDraw
import BPSW.PrimeMiddle
import BPSW.PrimeWidth

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PrimeInput BPSW.PrimeDraw

namespace BPSW.PrimeConfig

variable {X T Z R : ℕ} {u : Supply X T Z R} {v : Marginal u}

structure Parameters (v : Marginal u) where
  D : ℕ
  a : ℝ
  h : ℝ
  target : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  C : ℝ
  V : ℕ
  G : ℝ
  t : ℕ
  J : ℕ
  j : ℕ
  L : ℕ
  Q : ℕ
  H : ℝ
  Y : ℝ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < target
  hX : R ≤ X
  hzX : Z ≤ X
  cap : ∀ i ∈ u.I, modulus (large Z R i) ≤ R
  hD : R < Z^(D+1)
  hJ : X ≤ T^(2^J)
  hj : X ≤ Z*2^j
  hL : 0 < L
  hLT : L ≤ T
  hQ : 0 < Q
  hZ : Q^2 ≤ Z
  hY : 1 < Y
  space : Y ≤ (X:ℝ)/(L*R)
  tail : ∀ i ∈ u.I, (2:ℝ)^(plus Z i ∪ minus Z i).card / L ≤ H
  pop : 93 * Real.log X ≤ 100 * Real.log ((u.I.card:ℝ)*v.ρ/8)
  small : 2*(a*(2*G+1)) ≤ (Z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ Z
  product : 16*target*R ≤ (u.I.card:ℝ)*v.ρ
  hC : 0 < C
  hR : 0 < R
  ht : 0 < t
  fixed : 8*(t:ℝ)*R ≤ (u.I.card:ℝ)*v.ρ
  energy : PrimePair.upper X D Z Q j u.I.card v.ρ H Y ≤ (C/16)*(u.I.card:ℝ)^2
  overlap : (u.I.card:ℝ) * ((R:ℝ)/v.ρ + (2:ℝ)^D * X * (1 + Real.log L + H)) ≤
    (G/64)*(u.I.card:ℝ)^2
  large_fee : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ target/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h target G D ≤ (target/8)*((degree:ℝ)+1)

variable (q : Parameters v)

theorem width {i : ℕ} (hi : i ∈ u.I) : (large Z R i).card ≤ q.D := by
  have hz : 1 ≤ Z := (by decide : 1 ≤ 3).trans (u.ht.trans u.hz)
  have he : Z^(large Z R i).card ≤ modulus (large Z R i) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun r hr => (mem_high.mp (Finset.mem_inter.mp hr).2).2.1.le
  by_contra! h
  exact (not_le.mpr q.hD) ((Nat.pow_le_pow_right hz h).trans (he.trans (q.cap i hi)))

noncomputable def plan (q : Parameters v) : PoolOutput.Plan (source v) where
  D := q.D
  z := Z
  a := q.a
  h := q.h
  T := q.target
  K := q.K
  degree := q.degree
  s := q.s
  m := q.m
  qmax := q.qmax
  C := q.C
  V := q.V
  G := q.G
  M := (2:ℝ)^q.J + 12*q.J*T
  R := R
  t := q.t
  ha := q.ha
  hh := q.hh
  hG := q.hG
  hT := q.hT
  hz := (by decide : 0 < 3).trans_le (u.ht.trans u.hz)
  hs := fun _ h => (mem_high.mp h).2.1.le
  width := fun _ hi => width q hi
  pop := q.pop
  small := q.small
  floor := q.floor
  cap := q.cap
  product := q.product
  hC := q.hC
  hM := by positivity
  hR := q.hR
  ht := q.ht
  fixed := q.fixed
  energy := by
    have hz := (by decide : 1 < 3).trans_le (u.ht.trans u.hz)
    have hx := q.hR.trans_le q.hX
    refine le_trans (PrimePair.energy (data v) (cover v q.hL q.hLT) hx u.prime
      (S := high Z R) (fun _ _ => Finset.inter_subset_right) ?_
      (fun _ hi => width q hi) q.tail q.hQ hz q.hZ q.hj q.hY) q.energy
    intro r hr
    obtain ⟨hp,hl,hu⟩ := mem_high.mp hr
    have hL := q.hL
    have hr' := hp.pos
    exact ⟨hp,hl,hu.trans q.hX,fun h => (not_lt.mpr (mem_low.mp h).2.2) hl,
      q.space.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)))⟩
  overlap := (PoolNumeric.overlap (data v) (cover v q.hL q.hLT)
    (fun _ hi => width q hi) q.cap q.tail).trans q.overlap
  middle := by
    intro i hi
    rw [PoolPrivate.middle]
    have hn := PrimeMiddle.width (Z := Z) u.ht q.J ((u.interval i hi).1.trans q.hJ)
    exact add_le_add (by exact_mod_cast hn :
      ((medium T Z i).card:ℝ) ≤ (2:ℝ)^q.J)
      (PrimeMiddle.bound u.ht q.J (q.hzX.trans q.hJ))
  large := q.large_fee
  degree_bound := q.degree_bound
  pos := q.pos
  pair := q.pair
  count := q.count
  risk := q.risk

theorem result : Nonempty (PoolOutput.Result (plan q)) :=
  PoolOutput.select _

end BPSW.PrimeConfig

#check @BPSW.PrimeConfig.width
#check @BPSW.PrimeConfig.plan
#check @BPSW.PrimeConfig.result
#print axioms BPSW.PrimeConfig.width
#print axioms BPSW.PrimeConfig.plan
#print axioms BPSW.PrimeConfig.result
