import BPSW.PoolSmoothed

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.PaidFamily BPSW.PaidDesign BPSW.HitPool BPSW.PoolCoins
open BPSW.PoolSmoothed BPSW.HitJoint BPSW.HitCharge

namespace BPSW.PoolRates

variable {X V : ℕ} {f : Family X} (s : Input f) {C H : ℝ}

noncomputable def charge (a h T H : ℝ) (D : ℕ) :=
  ((D:ℝ)+1)*T + T^2*((D:ℝ)/a + D*(h^2/a)^2*H)

theorem upper (h : overlap (all f) (support f) ≤ H*(f.W.card:ℝ)^2) :
    budget (all f) (support f) s.D (s.T/f.W.card) (s.a/f.W.card) (s.h^2/s.a) ≤
      charge s.a s.h s.T H s.D := by
  have hn := Finset.card_pos.mpr f.nonempty
  have hp := s.ha
  unfold budget charge
  rw [number,Nat.cast_add,Nat.cast_one]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (s.D:ℝ)*(s.h^2/s.a)^2)))
    (by positivity : 0 ≤ (s.T/f.W.card)^2))) ?_
  exact le_of_eq (by field_simp)

structure Check (s : Input f) (V : ℕ) (C H : ℝ) : Prop where
  energy : PoolCoins.energy (all f) (support f) ≤ C*(f.W.card:ℝ)^2
  overlap : HitPool.overlap (all f) (support f) ≤ H*(f.W.card:ℝ)^2
  large : s.h^2 ≤ s.a
  degree : (s.degree:ℝ)+1 ≤ s.T/8
  pos : 1 < V
  pair : 100*((C+2*s.D+1)*s.a^2) ≤ Real.log V
  count : 4*(s.a*(s.D+1:ℝ)) ≤ (s.K:ℝ)+1
  risk : 10*charge s.a s.h s.T H s.D ≤ (s.T/8)*((s.degree:ℝ)+1)

noncomputable def rates (h : Check s V C H) : Rates (pool (setup s)) (s.T/8) V where
  α := s.a/f.W.card
  η := s.h^2/s.a
  t := (s.T/8)*((s.degree:ℝ)+1)
  ha := div_pos s.ha (Nat.cast_pos.mpr (Finset.card_pos.mpr f.nonempty))
  hη := div_nonneg (sq_nonneg _) s.ha.le
  hη' := (div_le_one s.ha).mpr h.large
  hp := by
    intro r _
    change s.a/f.W.card * links (all f) (support f) r ≤ coin (all f) (support f) s.a s.h r
    rw [coin,main,number]
    exact le_add_of_nonneg_right (by have ha := s.ha; unfold extra; positivity)
  hl := by
    intro i _ r hr
    exact (PoolPoint.point _ _ s.ha (log_le s)
      (f.carries r (Finset.inter_subset_right hr)).1.pos).2
  he := div_nonneg s.hT.le (by norm_num)
  ht := by have ht := s.hT; positivity
  hs := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left h.degree (div_nonneg s.hT.le (by norm_num))
  hd := le_rfl
  hV := h.pos
  pair := by
    change PairMoment.cost f.S (setup s).p / Real.log V ≤ 1/100
    rw [div_le_div_iff₀ (Real.log_pos (by exact_mod_cast h.pos)) (by norm_num)]
    linarith only [(limits s h.energy).2,h.pair]
  count := by
    change (∑ r ∈ f.S, (setup s).p r)/((s.K:ℝ)+1) ≤ 1/4
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(limits s h.energy).1,h.count]
  risk := by
    change 2*budget (all f) (support f) s.D (s.T/f.W.card) (s.a/f.W.card) (s.h^2/s.a) /
      ((s.T/8)*((s.degree:ℝ)+1)) ≤ 1/5
    have ht := s.hT
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [upper s h.overlap,h.risk]

end BPSW.PoolRates

#check @BPSW.PoolRates.upper
#check @BPSW.PoolRates.rates
#print axioms BPSW.PoolRates.upper
#print axioms BPSW.PoolRates.rates
