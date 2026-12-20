import BPSW.SlotValue

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MassBox BPSW.MassTarget BPSW.MassFilter BPSW.MassRamp BPSW.MassData
open BPSW.SlotReplace BPSW.SlotTelescoping BPSW.SlotValue BPSW.MassConvolution

namespace BPSW.SlotSum


noncomputable def centerSum (s m : ℕ) (f : Weight) :=
  scale (N s m) * ∑ i ∈ Finset.Ioc (N s m) (2*N s m), f i * (F s m i - center s m)

noncomputable def lastTerm (p R w n : ℕ) (e : ℝ) (i : ℕ) :=
  T (P w) i n (level e (tests p R i) n)

noncomputable def single (w : ℕ) (c : ℝ) (i : ℕ) := U w i c / Real.log i

noncomputable def shift (p R w n : ℕ) (e c : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.Ico 1 n, V (P w) (fun d => U w d c) e (tests p R i) i j

noncomputable def square (p R w n : ℕ) (e c : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.Ico 1 n, E (P w) (fun d => U w d c) e (tests p R i) i j

structure Grid (s r p m n w : ℕ) : Prop where
  positive : 0 < denom s r p
  height : 2 ≤ n
  exists_cut : ∃ t : ℕ, 1 < t ∧ w ≤ t ∧ 2*N s m ≤ t^n ∧
    ∀ i ∈ Finset.Ioc (N s m) (2*N s m), ∀ q : ℕ, 1 ≤ q → q ≤ t → ramp p (denom s r p) i q = 0

variable {s r p m n w : ℕ} (a : Grid s r p m n w) (e c : ℝ)

include a in
theorem identity : total s r p m =
    centerSum s m (lastTerm p (denom s r p) w n e) +
    e * centerSum s m (single w c) +
    centerSum s m (shift p (denom s r p) w n e c) +
    centerSum s m (square p (denom s r p) w n e c) := by
  let I := Finset.Ioc (N s m) (2*N s m)
  let R := denom s r p
  have he : composites (N s m) = I.filter (fun i => ¬ i.Prime) := by
    ext i
    simp only [composites,primes,I,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  obtain ⟨t,ht,hw,hx,hu⟩ := a.exists_cut
  have hn := a.height
  have hh (i : ℕ) (hi : i ∈ I) :
      (if i.Prime then 0 else weight p R i) =
      lastTerm p R w n e i + e * single w c i + shift p R w n e c i + square p R w n e c i := by
    obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp hi
    have hm : 1 < i := lt_of_le_of_lt (by unfold N; exact Nat.pow_pos (by decide)) hl
    have h := SlotTelescoping.identity (P w) (fun d => U w d c) e (tests p R i)
      hm (show 1 ≤ n by omega)
    rw [SlotJoin.first,if_neg (by omega : n ≠ 1)] at h
    rw [← value hm ht (hh.trans hx) a.positive hw (hu i hi)]
    exact h
  rw [total,he,Finset.sum_filter]
  unfold centerSum
  rw [mul_left_comm e,← mul_add,← mul_add,← mul_add,Finset.mul_sum _ _ e,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := hh i hi
  unfold R at hi'
  by_cases hp : i.Prime
  · rw [if_pos hp] at hi'
    rw [if_neg (not_not.mpr hp)]
    linarith only [congrArg (fun x => x * (F s m i - center s m)) hi']
  · rw [if_neg hp] at hi'
    rw [if_pos hp,hi']
    ring

include a in
theorem enough
    (hl : centerSum s m (lastTerm p (denom s r p) w n e) ≤ center s m/64)
    (hu : e * centerSum s m (single w c) ≤ center s m/64)
    (hv : centerSum s m (shift p (denom s r p) w n e c) ≤ center s m/64)
    (hq : centerSum s m (square p (denom s r p) w n e c) ≤ center s m/64) :
    Correlation s r p m := by
  rw [Correlation,identity a e c]
  linarith only [hl,hu,hv,hq]

end BPSW.SlotSum

#check @BPSW.SlotSum.identity
#check @BPSW.SlotSum.enough
#print axioms BPSW.SlotSum.identity
#print axioms BPSW.SlotSum.enough
