import BPSW.CleanSupply

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffFiber BPSW.CutoffPool BPSW.PrimeStage
open BPSW.PrimeInput BPSW.PaidFamily BPSW.MasterCrt BPSW.CleanSupply

namespace BPSW.CleanBatch

variable {J Z n A X T B H W U P V D : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W}

structure Ready (d : Scalars X T Z U B H W) (s : Menu J) (A n P V : ℕ) where
  u : Supply X T Z X
  q : Batch u s d A n
  ha : 2 ≤ A
  hp : P = 1 ∨ P.Prime ∧ 2 < P
  clear : ∀ i ∈ u.I, ¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1
  low : CutoffPaid.lowOrder u V
  hv : 0 < V

theorem select (w : Raw X T Z U H) {k a : ℕ} {ε Y : ℝ} (ha : 2 ≤ A)
    (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z) (hd : 2 ≤ D) (hp : P = 1 ∨ P.Prime ∧ D < P)
    (hl : s.L^2 ≤ Z) (hs : ((exceptional s A d.D).card:ℝ) ≤
      Fintype.card (Grid d.D s.L) * ε) (hε : 0 ≤ ε) (hJ : 0 < J)
    (hc : feeAll X D Z (2^a) Y + CutoffCarrier.feeAll X d.D Z d.j d.Y ε +
      (J:ℝ)*(n*d.N:ℕ) ≤ w.I.card)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hh : H < B^n) :
    Nonempty (Ready d s A n P (2^a)) := by
  have hn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
    exact (not_lt.mpr d.hH) hh
  have hz : 1 < Z := (by decide : 1 < 3).trans_le (w.ht.trans w.hz)
  have h₁ : 0 ≤ CutoffCarrier.feeAll X d.D Z d.j d.Y ε := by
    have := Real.log_pos d.hY
    have := Real.log_pos (by exact_mod_cast hz : (1:ℝ) < Z)
    unfold CutoffCarrier.feeAll PrimeCharge.fee
    positivity
  have h₂ : 0 < (J:ℝ)*(n*d.N:ℕ) := by have := d.hN; positivity
  obtain ⟨u,hu,hwin,hpow,hclear⟩ := supply (k := a) w hy hx (by omega : 0 < D) hp
    (by linarith only [hc,h₁,h₂])
  obtain ⟨q⟩ := CutoffPool.select (d := d) hwin hl hs hJ
    (by linarith only [hc,hu]) hk hw hh
  exact ⟨⟨u,q,ha,hp.imp_right (fun h => ⟨h.1,hd.trans_lt h.2⟩),hclear,hpow,by positivity⟩⟩

variable (w : Ready d s A n P V)

abbrev family := w.q.result.o.g

noncomputable def pool :=
  PaidDesign.pool (PoolSmoothed.setup (PoolReady.input (PoolOutput.input w.q.result) w.q.result.o))

theorem paid : ∃ f : HitPaid.Paid (pool w), f.F.card = d.t :=
  PoolReady.paid _ _ d.ht

noncomputable def rates : HitJoint.Rates (pool w) (d.target/8) d.V :=
  PoolReady.rates _ _

theorem mass : ((pool w).I.card:ℝ)*(pool w).ρ = d.target := by
  have hn := Finset.card_pos.mpr (family w).nonempty
  change ((Finset.univ : Finset ↥(family w).W).card:ℝ)*(d.target/(family w).W.card) = _
  rw [Finset.card_univ,Fintype.card_coe,mul_div_cancel₀ _ (by positivity)]

theorem price (r) (hr : r ∈ (pool w).S) : (pool w).p r * r ≤ d.a*(2*d.G+1) := by
  let z := PoolReady.input (PoolOutput.input w.q.result) w.q.result.o
  exact PoolPoint.price (PoolSmoothed.positive (family w)) z.ha (PoolSmoothed.log_le z)
    (z.hz.trans_le (z.hs r hr)) (by rw [PoolSmoothed.number]; exact z.freq r hr)

theorem power :
    2^(Monoid.exponent (ZMod (modulusD (family w)))ˣ).factorization 2 ∣ 60*s.E w.q.k*V := by
  have hp := Nat.pos_of_dvd_of_pos (s.dvd w.q.k) (NeZero.pos s.L)
  have hv := w.hv
  refine CutoffPaid.power w.q w.ha (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (by positivity) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 60) _) _) ?_
  exact fun i hi r hr h2 hz hd => (w.low i hi r hr h2 hz hd).trans (dvd_mul_left _ _)

end BPSW.CleanBatch

#check @BPSW.CleanBatch.select
#check @BPSW.CleanBatch.pool
#check @BPSW.CleanBatch.paid
#check @BPSW.CleanBatch.rates
#check @BPSW.CleanBatch.mass
#check @BPSW.CleanBatch.price
#check @BPSW.CleanBatch.power
#print axioms BPSW.CleanBatch.select
#print axioms BPSW.CleanBatch.pool
#print axioms BPSW.CleanBatch.paid
#print axioms BPSW.CleanBatch.rates
#print axioms BPSW.CleanBatch.mass
#print axioms BPSW.CleanBatch.price
#print axioms BPSW.CleanBatch.power
