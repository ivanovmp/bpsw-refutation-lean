import BPSW.PoolPrepare

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidDesign BPSW.PaidFamily BPSW.HitPool
open BPSW.PoolCoins BPSW.PoolTrim BPSW.PoolSmoothed BPSW.PoolPrepare

namespace BPSW.PoolReady

variable {X t : ℕ} {f : Family X} {G : ℝ}

structure Data (f : Family X) (G : ℝ) where
  D : ℕ
  z : ℕ
  a : ℝ
  h : ℝ
  T : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  C : ℝ
  V : ℕ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < T
  hz : 0 < z
  hs : ∀ r ∈ f.S, z ≤ r
  width : ∀ i ∈ f.W, (labels f i).card ≤ D
  pop : 93 * Real.log X ≤ 100 * Real.log ((f.W.card:ℝ)/2)
  small : 2*(a*(2*G+1)) ≤ (z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ z
  product : ∀ i ∈ f.W,
    4*(T/f.W.card)*(∏ r ∈ labels f i, (r:ℝ)) ≤ (a/h^2)^(labels f i).card
  energy : PoolCoins.energy f.W (labels f) ≤ C*(f.W.card:ℝ)^2
  hC : 0 ≤ C
  overlap : 4*weight f.W (labels f) ≤ G*(f.W.card:ℝ)^2
  large : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ T/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h T G D ≤ (T/8)*((degree:ℝ)+1)

variable (d : Data f G) (o : Outcome f t G)

theorem twice : (f.W.card:ℝ) ≤ 2*(o.g.W.card:ℝ) := by
  have hh := o.size
  exact_mod_cast (show f.W.card ≤ 2*o.g.W.card by omega)

theorem squares : (f.W.card:ℝ)^2 ≤ 2*(o.g.W.card:ℝ)^2 := by
  have hh : 3*(f.W.card:ℝ) ≤ 4*(o.g.W.card:ℝ) := by exact_mod_cast o.size
  nlinarith only [pow_le_pow_left₀ (by positivity) hh 2, sq_nonneg (o.g.W.card:ℝ)]

noncomputable def input (d : Data f G) (o : Outcome f t G) : Input o.g where
  D := d.D
  z := d.z
  a := d.a
  h := d.h
  G := 2*G
  T := d.T
  K := d.K
  degree := d.degree
  s := d.s
  m := d.m
  qmax := d.qmax
  ha := d.ha
  hh := d.hh
  hG := mul_nonneg (by norm_num) d.hG.le
  hT := d.hT
  hz := d.hz
  hs := fun r hr => d.hs r (o.high hr)
  width := fun i => (Finset.card_le_card (o.support i)).trans (d.width _ (o.sub i.property))
  pop := by
    have hn := Finset.card_pos.mpr f.nonempty
    exact d.pop.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith only [twice o])) (by norm_num))
  freq := fun r _ => o.freq r
  small := d.small
  product := by
    intro i
    have hp := Finset.card_pos.mpr f.nonempty
    have hq := Finset.card_pos.mpr o.g.nonempty
    have hx := (supports f).large
    have hh : 0 < d.h := lt_of_lt_of_le (add_pos_of_pos_of_nonneg zero_lt_one
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))) d.hh
    have hl := div_pos d.ha (sq_pos_of_pos hh)
    have hT := d.hT
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
      (PoolTransfer.product (o.support i) hl
        (fun r hr => d.floor.trans (Nat.cast_le.mpr (d.hs r (Finset.mem_inter.mp hr).2)))
        (by positivity) (d.product i.val (o.sub i.property)))
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (twice o) hT.le]

theorem check : PoolRates.Check (input d o) d.V (2*d.C) G where
  energy := by
    refine o.energy.trans (d.energy.trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left (squares o) d.hC]
  overlap := by
    refine o.overlap.trans ?_
    nlinarith only [d.overlap,mul_le_mul_of_nonneg_left (squares o) d.hG.le,
      mul_nonneg d.hG.le (sq_nonneg (o.g.W.card:ℝ))]
  large := d.large
  degree := d.degree_bound
  pos := d.pos
  pair := d.pair
  count := d.count
  risk := d.risk

noncomputable def rates (d : Data f G) (o : Outcome f t G) :
    HitJoint.Rates (pool (setup (input d o))) (d.T/8) d.V :=
  PoolRates.rates _ (check d o)

theorem paid (ht : 0 < t) :
    ∃ D : HitPaid.Paid (pool (setup (input d o))), D.F.card = t := by
  obtain ⟨D,hD⟩ := PaidDesign.paid (setup (input d o)) o.F
    (Finset.card_pos.mp (o.count.symm ▸ ht)) o.empty
  exact ⟨D,(congrArg Finset.card hD).trans o.count⟩

end BPSW.PoolReady

#check @BPSW.PoolReady.twice
#check @BPSW.PoolReady.squares
#check @BPSW.PoolReady.check
#check @BPSW.PoolReady.rates
#check @BPSW.PoolReady.paid
#print axioms BPSW.PoolReady.twice
#print axioms BPSW.PoolReady.squares
#print axioms BPSW.PoolReady.check
#print axioms BPSW.PoolReady.rates
#print axioms BPSW.PoolReady.paid
