import BPSW.PoolPoint
import BPSW.PaidDesign
import BPSW.HitJoint

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.PaidFamily BPSW.PaidDesign BPSW.HitPool BPSW.PoolCoins
open BPSW.PoolPoint BPSW.HitJoint

namespace BPSW.PoolSmoothed

variable {X : ℕ} {f : Family X}

abbrev all (f : Family X) := (Finset.univ : Finset ↥f.W)

theorem number (f : Family X) : (all f).card = f.W.card := Fintype.card_coe _

theorem positive (f : Family X) : 0 < (all f).card :=
  (number f).symm ▸ Finset.card_pos.mpr f.nonempty

structure Input (f : Family X) where
  D : ℕ
  z : ℕ
  a : ℝ
  h : ℝ
  G : ℝ
  T : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 ≤ G
  hT : 0 < T
  hz : 0 < z
  hs : ∀ r ∈ f.S, z ≤ r
  width : ∀ i, (support f i).card ≤ D
  pop : 93 * Real.log X ≤ 100 * Real.log f.W.card
  freq : ∀ r ∈ f.S, (links (all f) (support f) r:ℝ) * r ≤ G * f.W.card
  small : 2*(a*(G+1)) ≤ (z:ℝ)^(11/100:ℝ)
  product : ∀ i, 2*(T/f.W.card)*(∏ r ∈ support f i, (r:ℝ)) ≤ (a/h^2)^(support f i).card

variable (s : Input f)

theorem log_le : 1 ≤ s.h := by
  have hx := (PaidFamily.supports f).large
  exact le_trans (le_add_of_nonneg_right (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ X by omega)))) s.hh

theorem point {r : ℕ} (hr : r ∈ f.S) : let p := coin (all f) (support f) s.a s.h r
    0 < p ∧ p ≤ s.a*(s.G+1)/s.z ∧ 2*p ≤ (r:ℝ)^(-89/100:ℝ) ∧ p ≤ 1 :=
  ⟨(PoolPoint.point _ _ s.ha (log_le s) (s.hz.trans_le (s.hs r hr))).1,
    upper (positive f) s.ha (log_le s) s.hz (s.hs r hr)
      (by rw [number]; exact s.freq r hr) s.small⟩

noncomputable def setup : Setup f where
  D := s.D
  z := s.z
  ρ := s.T/f.W.card
  η := s.a*(s.G+1)/s.z
  p := coin (all f) (support f) s.a s.h
  K := s.K
  degree := s.degree
  s := s.s
  m := s.m
  qmax := s.qmax
  width := s.width
  prob _ h := ⟨(point s h).1.le,(point s h).2.2.2⟩
  small _ h := (point s h).2.2.1
  hz := s.hz
  hs := s.hs
  pop := s.pop
  hρ := div_pos s.hT (Nat.cast_pos.mpr (Finset.card_pos.mpr f.nonempty))
  hη := div_nonneg (mul_nonneg s.ha.le (by linarith [s.hG])) (Nat.cast_nonneg _)
  hi _ h := (point s h).2.1
  feasible i := PoolPoint.feasible _ _ s.ha i (fun r hr =>
    (f.carries r (Finset.inter_subset_right hr)).1.pos) (s.product i)

theorem limits {C : ℝ} (hc : energy (all f) (support f) ≤ C*(f.W.card:ℝ)^2) :
    (∑ r ∈ f.S, (setup s).p r) ≤ s.a*(s.D+1:ℝ) ∧
    PairMoment.cost f.S (setup s).p ≤ (C+2*s.D+1)*s.a^2 := by
  have hx := (supports f).large
  refine bounds (by omega : 0 < X) ?_ s.hh s.ha.le (positive f) (fun i _ => s.width i)
    (fun _ _ => Finset.inter_subset_right) (by rwa [number])
  intro r hr
  obtain ⟨hp,_,q,hq,hd⟩ := f.carries r hr
  exact ⟨hp.one_lt,(Nat.le_of_dvd (by omega) hd).trans (f.interval q hq).1⟩

end BPSW.PoolSmoothed

#check @BPSW.PoolSmoothed.number
#check @BPSW.PoolSmoothed.positive
#check @BPSW.PoolSmoothed.log_le
#check @BPSW.PoolSmoothed.point
#check @BPSW.PoolSmoothed.limits
#print axioms BPSW.PoolSmoothed.number
#print axioms BPSW.PoolSmoothed.positive
#print axioms BPSW.PoolSmoothed.log_le
#print axioms BPSW.PoolSmoothed.point
#print axioms BPSW.PoolSmoothed.limits
