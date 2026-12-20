import BPSW.LineSlice
import BPSW.LineSpace
import BPSW.NumberBandCost

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.PrimeStage BPSW.CleanBand

namespace BPSW.LineCover

variable {X T Z A B H W d a k n w v z g c P b L τ : ℕ}
    {x : Scalars X T Z A B H W}

structure Fit (x : Scalars X T Z A B H W) (d a k n w v g c P b L τ : ℕ) : Prop where
  hd : 1 ≤ d
  hD : 1 ≤ x.D
  hs : 1 ≤ x.s
  hc : 100000000*d*x.D ≤ c
  hk : k = c*(x.s+1)
  hm : k < 50*(x.m+1)
  hτ : 10000000*τ ≤ x.s+1
  hX : X ≤ 2^n
  hn : 3 ≤ n
  hnk : n ≤ k
  ha : 2*a ≤ n
  hna : n ≤ 4*d*a
  hZ : Z = 2^(2*a)
  hv : v ≤ k
  hP : P ≤ k
  hb : b ≤ k
  hp : 10000*c*b ≤ P
  ht : 2^(1000*P) ≤ X
  hq : 0 < P
  hmax : 2^P ≤ x.qmax
  hw : w+b*k+n ≤ 2^P
  hj : 2*n*x.K ≤ w
  hL : 0 < L
  hr : 10000*d*(x.K+k) ≤ L*k
  hg : 100*g ≤ L*k
  hwin : w+1 ≤ 2^v
  hpay : CleanNeeds.ceiling x ≤ 2^v
  heta : x.a*(2*x.G+1)/Z ≤ 1/(2:ℝ)^a
  hsum : 100*k ≤ 2^k

variable (p : Fit x d a k n w v g c P b L τ) (C : HitTorsion.Control x.V)
    (hc : ∀ j, C.cap j ≤ 2^g*j^τ)

include p C hc

theorem available (R : ℕ) (hR : R ∈ Finset.Ico L b) :
    ∃ y : Slice x, y.lo = 2^(R*k) ∧ y.hi = 2^(2*(R*k)) ∧
      (∀ j, 0 < j → j < y.q →
        y.L^((x.s+1)*(x.D+1))*X^y.h*C.cap j*X^y.e ≤ y.lo) ∧
      Real.sqrt (charge y (CleanNeeds.ceiling x)) ≤ 1/(2:ℝ)^k := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hR
  have hr := Nat.mul_le_mul_right k hl
  have ht := Nat.mul_le_mul_right k hu.le
  have h₀ := p.hL.trans_le hl
  have hp := (Nat.mul_le_mul_left (10000*c) hu.le).trans p.hp
  have hs : x.s ≤ k := by
    have := p.hd
    have := p.hD
    have h : 0 < c := lt_of_lt_of_le (by positivity) p.hc
    rw [p.hk]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h)
  obtain ⟨hf,hs',hτ⟩ := LinePrice.algebra p.hd p.hD p.hs h₀ p.hc p.hk p.hτ
    (r := R*k) rfl rfl rfl
  obtain ⟨h1,h2,h3,h4⟩ := LinePrice.fees p.hd (by have := p.hn; omega : 1 ≤ n)
    p.hnk p.hna p.hv hs (hp.trans p.hP) (p.hr.trans hr) hf hs' rfl
  let y := LineSlice.slice x n a (R*k/(4*n)) w P (10000*c*R) k R
    p.hX p.hn p.ha p.hZ rfl h4 p.ht p.hq (by have := p.hw; omega) h₀ p.hm hp p.hmax p.hj
  refine ⟨y,rfl,rfl,?_,NumberBandCost.bound y rfl rfl rfl p.hwin rfl p.hZ p.hpay
    p.heta rfl h1 h2 h3⟩
  have hf' := le_trans (Nat.mul_le_mul_right _ p.hd) (show
    d*(1000*(6*(x.s+1)+2*(x.s+1)*(x.D+1)*(100*R))) ≤ R*k by linarith only [hf])
  rw [one_mul] at hf'
  exact fun j _ hj => LineSpace.room C p.hX (h := R*k/(4*n)) rfl (p.hg.trans hr)
    hc hτ hf' j hj

theorem cover (a' : CleanScale.Plan x v z) (hl : a'.L = 2^(L*k))
    (hh : a'.H = 2^(b*k)) : Nonempty (Cover a' C) := by
  have he (i : ↥(Finset.Ico L b)) := available p C hc i i.property
  choose f hf using he
  refine ⟨{
    κ := ↥(Finset.Ico L b)
    f := f
    spans := ?_
    room := fun i => (hf i).2.2.1
    fee := LineSpace.sum _ p.hb p.hsum (fun i => (hf i).2.2.2)
  }⟩
  rw [hl,hh]
  intro i hi hu
  obtain ⟨R,hR,hr,hb⟩ := LineSpace.spans p.hL i hi hu
  let j : ↥(Finset.Ico L b) := ⟨R,hR⟩
  refine ⟨j,?_⟩
  rw [(hf j).1,(hf j).2.1]
  exact ⟨hr,hb⟩

end BPSW.LineCover

#check @BPSW.LineCover.available
#check @BPSW.LineCover.cover
#print axioms BPSW.LineCover.available
#print axioms BPSW.LineCover.cover
