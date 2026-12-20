import BPSW.PrimePhase

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.PrimePhase BPSW.PrimeInput BPSW.PrimeConfig

namespace BPSW.PrimeStage

variable {X T Z A B H W n : ℕ} {u : Supply X T Z X}

structure Scalars (X T Z A B H W : ℕ) where
  N : ℕ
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
  Y : ℝ
  hN : 0 < N
  hA : 0 < A
  hB : 1 < B
  hH : 0 < H
  hW : 0 < W
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < target
  hX : H ≤ X
  hzX : Z ≤ X
  hD : H < Z^(D+1)
  hJ : X ≤ T^(2^J)
  hj : X ≤ Z*2^j
  hL : 0 < L
  hLT : L ≤ T
  hQ : 0 < Q
  hZ : Q^2 ≤ Z
  hY : 1 < Y
  space : Y ≤ (X:ℝ)/(L*H)
  pop : 93 * Real.log X ≤ 100 * Real.log ((N:ℝ)*(1/((W:ℝ)*A))/8)
  small : 2*(a*(2*G+1)) ≤ (Z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ Z
  product : 16*target*((W:ℝ)*B*H) ≤ (N:ℝ)
  hC : 0 < C
  ht : 0 < t
  fixed : 8*(t:ℝ)*((W:ℝ)*B*H) ≤ (N:ℝ)
  energy : PrimePair.upper X D Z Q j N (1/((W:ℝ)*A)) ((W:ℝ)/L) Y ≤ (C/16)*(N:ℝ)^2
  overlap : W*B*(H:ℝ) + (2:ℝ)^D * X * (1 + Real.log L + (W:ℝ)/L) ≤
    (G/64)*(N:ℝ)
  large_fee : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ target/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h target G D ≤
    (target/8)*((degree:ℝ)+1)

variable (d : Scalars X T Z A B H W) (b : Block u A B H W n)

private theorem rise {n m c a t : ℝ} (hn : 0 < n) (hm : n ≤ m)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (h : n*a+t ≤ c*n^2) :
    m*a+t ≤ c*m^2 := by
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ m*(n*a+t) := by nlinarith only [mul_le_mul_of_nonneg_right hm ht]
    _ ≤ m*(c*n^2) := mul_le_mul_of_nonneg_left h (hn.le.trans hm)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hm
        (mul_nonneg (mul_nonneg hc hn.le) (hn.le.trans hm))
      nlinarith only [hh]

theorem low : 1/((W:ℝ)*A) ≤ b.v.ρ := by
  rw [b.eq]
  exact le_max_left _ _

theorem quota (d : Scalars X T Z A B H W) :
    (b.R:ℝ)/b.v.ρ ≤ (W:ℝ)*B*H := by
  have hw := d.hW
  have hh := d.hH
  have hb : 0 < B := by have := d.hB; omega
  rw [div_le_iff₀ b.v.pos,mul_comm,← div_le_iff₀ (by positivity),b.eq]
  exact le_max_right _ _

theorem energy (hn : d.N ≤ b.old.I.card) :
    PrimePair.upper X d.D Z d.Q d.j b.old.I.card b.v.ρ ((W:ℝ)/d.L) d.Y ≤
      d.C/16 * (b.old.I.card:ℝ)^2 := by
  have hw := d.hW
  have ha := d.hA
  have hc := d.hC
  have hx := d.hH.trans_le d.hX
  have h := d.energy
  unfold PrimePair.upper at h ⊢
  have hp := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hp)
      (by positivity) (low b)) le_rfl) (Nat.cast_nonneg _)) le_rfl) ?_
  exact rise (Nat.cast_pos.mpr d.hN) (Nat.cast_le.mpr hn)
    (div_nonneg hc.le (by norm_num)) (by positivity) h

theorem overlap (hn : d.N ≤ b.old.I.card) :
    (b.old.I.card:ℝ) * ((b.R:ℝ)/b.v.ρ +
      (2:ℝ)^d.D * X * (1 + Real.log d.L + (W:ℝ)/d.L)) ≤
      (d.G/64)*(b.old.I.card:ℝ)^2 := by
  have hg := d.hG
  rw [sq,mul_left_comm (d.G/64)]
  exact mul_le_mul_of_nonneg_left ((add_le_add (quota b d) le_rfl).trans
    (d.overlap.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))))
    (Nat.cast_nonneg _)

noncomputable def parameters (d : Scalars X T Z A B H W) (b : Block u A B H W n)
    (hn : d.N ≤ b.old.I.card) : Parameters b.v where
  D := d.D
  a := d.a
  h := d.h
  target := d.target
  K := d.K
  degree := d.degree
  s := d.s
  m := d.m
  qmax := d.qmax
  C := d.C
  V := d.V
  G := d.G
  t := d.t
  J := d.J
  j := d.j
  L := d.L
  Q := d.Q
  H := (W:ℝ)/d.L
  Y := d.Y
  ha := d.ha
  hh := d.hh
  hG := d.hG
  hT := d.hT
  hX := b.cap.trans d.hX
  hzX := d.hzX
  cap := b.top
  hD := b.cap.trans_lt d.hD
  hJ := d.hJ
  hj := d.hj
  hL := d.hL
  hLT := d.hLT
  hQ := d.hQ
  hZ := d.hZ
  hY := d.hY
  space := by
    have hr := b.hp
    have hl := d.hL
    exact d.space.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b.cap) (Nat.cast_nonneg _)))
  tail := fun i hi => div_le_div_of_nonneg_right
    (by exact_mod_cast b.spread i hi) (Nat.cast_nonneg _)
  pop := by
    have ha := d.hA
    have hw := d.hW
    have hn' := d.hN
    exact d.pop.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hn)
        (low b) (by positivity) (Nat.cast_nonneg _)) (by norm_num))) (by norm_num))

  small := d.small
  floor := d.floor
  product := by
    have ht := d.hT
    rw [← div_le_iff₀ b.v.pos,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (quota b d) (by positivity)).trans
      (d.product.trans (Nat.cast_le.mpr hn))
  hC := d.hC
  hR := b.hp
  ht := d.ht
  fixed := by
    rw [← div_le_iff₀ b.v.pos,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (quota b d) (by positivity)).trans
      (d.fixed.trans (Nat.cast_le.mpr hn))
  energy := energy d b hn
  overlap := overlap d b hn
  large_fee := d.large_fee
  degree_bound := d.degree_bound
  pos := d.pos
  pair := d.pair
  count := d.count
  risk := d.risk

theorem select {k : ℕ} (d : Scalars X T Z A B H W) (h : PrimeProduct.Window u A H)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hh : H < B^n)
    (hn : n*d.N ≤ u.I.card) :
    ∃ b : Block u A B H W n, ∃ hp : d.N ≤ b.old.I.card,
      Nonempty (PoolOutput.Result (plan (parameters d b hp))) := by
  obtain ⟨b⟩ := PrimePhase.select h d.hA d.hH d.hX d.hB hh hk d.hW hw
  have hn' : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
    exact (not_lt.mpr d.hH) hh
  have hp := Nat.le_of_mul_le_mul_left (hn.trans b.size) hn'
  exact ⟨b,hp,result _⟩

end BPSW.PrimeStage

#check @BPSW.PrimeStage.low
#check @BPSW.PrimeStage.quota
#check @BPSW.PrimeStage.energy
#check @BPSW.PrimeStage.overlap
#check @BPSW.PrimeStage.parameters
#check @BPSW.PrimeStage.select
#print axioms BPSW.PrimeStage.low
#print axioms BPSW.PrimeStage.quota
#print axioms BPSW.PrimeStage.energy
#print axioms BPSW.PrimeStage.overlap
#print axioms BPSW.PrimeStage.parameters
#print axioms BPSW.PrimeStage.select
