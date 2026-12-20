import BPSW.CutoffOrder
import BPSW.PrimeStage

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffFiber BPSW.CutoffGood BPSW.CutoffCarrier
open BPSW.PrimeStage BPSW.PrimeProduct BPSW.PrimeInput BPSW.PrimePhase
open BPSW.PaidFamily

namespace BPSW.CutoffPool

variable {J Z n A X T B H W U : ℕ} {s : Menu J} {u : Supply X T Z X}
    {d : Scalars X T Z U B H W}

structure Batch (u : Supply X T Z X) (s : Menu J) (d : Scalars X T Z U B H W)
    (A n : ℕ) where
  k : Fin J
  v : Supply X T Z X
  sub : v.I ⊆ u.I
  all : ∀ i ∈ v.I, good s A Z X k i
  b : Block v U B H W n
  many : d.N ≤ b.old.I.card
  result : PoolOutput.Result (PrimeConfig.plan (parameters d b many))

theorem select {k : ℕ} {ε : ℝ} (h : Window u U H)
    (hl : s.L^2 ≤ Z) (hs : ((exceptional s A d.D).card:ℝ) ≤
      Fintype.card (Grid d.D s.L) * ε) (hJ : 0 < J)
    (hc : feeAll X d.D Z d.j d.Y ε + (J:ℝ)*(n*d.N:ℕ) ≤ u.I.card)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hh : H < B^n) :
    Nonempty (Batch u s d A n) := by
  have hn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
    exact (not_lt.mpr d.hH) hh
  have hx : d.Y ≤ (X:ℝ)/H :=
    d.space.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr d.hH)
      (by exact_mod_cast Nat.le_mul_of_pos_left H d.hL))
  obtain ⟨i,v,hv,hm,hu,ha⟩ := CutoffGood.select h d.hD d.hY hx hl d.hj hs hJ
    (Nat.mul_pos hn d.hN) hc
  obtain ⟨b,hb,⟨q⟩⟩ := PrimeStage.select d hu hk hw hh hm
  exact ⟨⟨i,v,hv,ha,b,hb,q⟩⟩

variable (q : Batch u s d A n)

theorem sub : q.result.o.g.W ⊆ u.I :=
  q.result.o.sub.trans (q.result.sub.trans (q.b.sub.trans q.sub))

theorem point {r : ℕ} (hr : r ∈ q.result.f.S) :
    Nat.gcd (r-1) (s.E q.k)^A ≤ 2^(s.n q.k) := by
  obtain ⟨hp,_,i,hi,hd⟩ := q.result.f.carries r hr
  have hi' := q.b.sub (q.result.sub hi)
  have hz : r ∈ high Z q.b.R := q.result.high hr
  obtain ⟨_,hl,hu⟩ := mem_high.mp hz
  exact CutoffOrder.point (q.all i hi') (Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,
      mem_high.mpr ⟨hp,hl,hu.trans (q.b.cap.trans d.hX)⟩⟩)

theorem torsion (ha : 2 ≤ A) (r) (hr : r ∈ q.result.o.g.S) :
    Nat.gcd (r-1) (s.E q.k) ≤ 2^(s.n q.k / A + 1) :=
  CutoffOrder.cap ha (point q (q.result.o.high hr))

theorem two (ha : 2 ≤ A) (r) (hr : r ∈ q.result.o.g.S) :
    2^(r-1).factorization 2 ∣ s.E q.k :=
  CutoffOrder.two ha (point q (q.result.o.high hr))

end BPSW.CutoffPool

#check @BPSW.CutoffPool.select
#check @BPSW.CutoffPool.sub
#check @BPSW.CutoffPool.point
#check @BPSW.CutoffPool.torsion
#check @BPSW.CutoffPool.two
#print axioms BPSW.CutoffPool.select
#print axioms BPSW.CutoffPool.sub
#print axioms BPSW.CutoffPool.point
#print axioms BPSW.CutoffPool.torsion
#print axioms BPSW.CutoffPool.two
