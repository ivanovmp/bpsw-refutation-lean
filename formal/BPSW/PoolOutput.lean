import BPSW.PoolSupply

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolClass BPSW.PoolSelect BPSW.PoolTrim
open BPSW.PaidFamily BPSW.PoolSupply BPSW.PoolPrepare

namespace BPSW.PoolOutput

variable {X : ℕ} {d : Draw} {u : Source X d}

structure Plan (u : Source X d) where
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
  G : ℝ
  M : ℝ
  R : ℕ
  t : ℕ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < T
  hz : 0 < z
  hs : ∀ r ∈ u.S, z ≤ r
  width : ∀ i ∈ d.I, (w u i).card ≤ D
  pop : 93 * Real.log X ≤ 100 * Real.log (size d/8)
  small : 2*(a*(2*G+1)) ≤ (z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ z
  cap : ∀ i ∈ d.I, modulus (w u i) ≤ R
  product : 16*T*R ≤ size d
  hC : 0 < C
  hM : 0 < M
  hR : 0 < R
  ht : 0 < t
  fixed : 8*(t:ℝ)*R ≤ size d
  energy : cost d (logsum (w u)) ≤ (C/16)*(d.I.card:ℝ)^2
  overlap : cost d (common (w u)) ≤ (G/64)*(d.I.card:ℝ)^2
  middle : ∀ i ∈ d.I, ((d.B ∩ d.U i).card:ℝ) + ∑ r ∈ d.B, d.p r ≤ M
  large : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ T/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h T G D ≤ (T/8)*((degree:ℝ)+1)

structure Result (q : Plan u) where
  f : Family X
  sub : f.W ⊆ d.I
  high : f.S ⊆ u.S
  paid : ∃ J ⊆ d.B, (J.card:ℝ) ≤ 4*q.M ∧ PoolRestrict.paid f ⊆ u.A ∪ J
  o : Outcome f q.t q.G
  n : size d ≤ 4*(f.W.card:ℝ)
  width : ∀ i ∈ f.W, (labels f i).card ≤ q.D
  cap : ∀ i ∈ f.W, modulus (labels f i) ≤ q.R
  overlap : 4*weight f.W (labels f) ≤ q.G*(f.W.card:ℝ)^2
  energy : PoolCoins.energy f.W (labels f) ≤ q.C*(f.W.card:ℝ)^2

theorem select (q : Plan u) : Nonempty (Result q) := by
  obtain ⟨a,_,hn,hw,he,hm⟩ := PoolSelect.choose d (w u)
    (div_pos q.hG (by norm_num)) (div_pos q.hC (by norm_num)) q.hM q.overlap q.energy q.middle
  have hp := size_pos d
  have hpos : (hits d a).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (by linarith only [hn,hp] : (0:ℝ) < (hits d a).card))
  let f := family u hpos
  have hsub : f.W ⊆ d.I := PoolSupply.sub a
  have hov : 4*weight f.W (labels f) ≤ q.G*(f.W.card:ℝ)^2 := by
    rw [(PoolSupply.pair u hpos).1]
    change 4*weight (hits d a) (w u) ≤ q.G*((hits d a).card:ℝ)^2
    linarith only [hw]
  have hcap (i) (hi : i ∈ f.W) : modulus (labels f i) ≤ q.R := by
    rw [PoolSupply.eq u hpos hi]
    exact q.cap i (hsub hi)
  have hc : 4*(q.t*q.R) ≤ 3*f.W.card := by
    have hh : 4*((q.t:ℝ)*q.R) ≤ 3*((hits d a).card:ℝ) := by
      linarith only [q.fixed,hn,hp]
    exact_mod_cast hh
  obtain ⟨o⟩ := prepare q.hG hov q.ht q.hR hc hcap
  refine ⟨⟨f,hsub,PoolSupply.high u hpos,
    ⟨d.B ∩ a,Finset.inter_subset_left,hm,PoolSupply.paid u hpos⟩,o,hn,?_,hcap,hov,?_⟩⟩
  · intro i hi
    rw [PoolSupply.eq u hpos hi]
    exact q.width i (hsub hi)
  · rw [(PoolSupply.pair u hpos).2]
    change PoolCoins.energy (hits d a) (w u) ≤ q.C*((hits d a).card:ℝ)^2
    linarith only [he]

variable {q : Plan u} (b : Result q)

noncomputable def input (b : Result q) : PoolReady.Data b.f q.G where
  D := q.D
  z := q.z
  a := q.a
  h := q.h
  T := q.T
  K := q.K
  degree := q.degree
  s := q.s
  m := q.m
  qmax := q.qmax
  C := q.C
  V := q.V
  ha := q.ha
  hh := q.hh
  hG := q.hG
  hT := q.hT
  hz := q.hz
  hs := fun r hr => q.hs r (b.high hr)
  width := b.width
  pop := q.pop.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
    (div_pos (size_pos d) (by norm_num)) (by linarith only [b.n])) (by norm_num))
  small := q.small
  floor := q.floor
  product := by
    intro i hi
    have hh := (supports b.f).large
    have hp : 0 < q.h := lt_of_lt_of_le (add_pos_of_pos_of_nonneg zero_lt_one
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))) q.hh
    have hn := Finset.card_pos.mpr b.f.nonempty
    refine le_trans ?_ (one_le_pow₀ ((one_le_div (sq_pos_of_pos hp)).mpr q.large))
    have hr : (∏ r ∈ labels b.f i, (r:ℝ)) ≤ q.R := by
      simpa only [modulus,Nat.cast_prod,id_eq] using (Nat.cast_le (α := ℝ)).mpr (b.cap i hi)
    refine le_trans (mul_le_mul_of_nonneg_left hr (by have := q.hT; positivity)) ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_one (by positivity)]
    linarith only [q.product,b.n]
  energy := b.energy
  hC := q.hC.le
  overlap := b.overlap
  large := q.large
  degree_bound := q.degree_bound
  pos := q.pos
  pair := q.pair
  count := q.count
  risk := q.risk

end BPSW.PoolOutput

#check @BPSW.PoolOutput.select
#check @BPSW.PoolOutput.input
#print axioms BPSW.PoolOutput.select
#print axioms BPSW.PoolOutput.input
