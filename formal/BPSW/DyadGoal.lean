import BPSW.WideGoal
import BPSW.DyadPhase
import BPSW.DyadLoss
import BPSW.DyadDegree

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.DyadGoal


open Filter BPSW.WideLate BPSW.DyadPhase

noncomputable def exceptional (N q U k : ℕ) (t : ℝ) :=
  (Finset.Ioc N (2*N)).filter fun n =>
    U*(1/(2:ℝ)^k) < ‖total k U (coeff q t n)‖

def Count : Prop := ∀ N q r k : ℕ, ∀ t : ℝ,
  2^20 ≤ k → 2^(k^20) ≤ N → 6^200 ≤ N → 1 ≤ q → q^40 ≤ N →
  (N:ℝ) ≤ |t|^3 → |t|^6 ≤ (N:ℝ)^k →
  (q*2^r)^5 ≤ N^4 → N^4 < (2*q*2^r)^5 →
    (exceptional N q (2^r) k t).card^40 ≤ N^39

theorem length {q N : ℕ} (hq : 1 ≤ q) (h : q^40 ≤ N) :
    ∃ r : ℕ, (q*2^r)^5 ≤ N^4 ∧ N^4 < (2*q*2^r)^5 := by
  have hn := (one_le_pow₀ (n:=40) hq).trans h
  have he : ∃ r : ℕ, N^4 < (2*q*2^r)^5 := by
    refine ⟨N^4, Nat.lt_two_pow_self.trans_le ?_⟩
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*q)).trans
      (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  generalize hx : Nat.find he = r
  cases r with
  | zero =>
    rw [pow_zero,mul_one]
    exact (pow_le_pow_right₀ hq (by decide : 5 ≤ 40)).trans
      (h.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  | succ r =>
    have hh := Nat.find_min he (show r < Nat.find he by omega)
    rw [pow_succ' (2:ℕ) r,← mul_assoc,mul_comm q 2]
    exact le_of_not_gt hh

theorem dyadic (h : Count) : WideGoal.Dyadic := by
  intro D hD
  filter_upwards [WideLate.eventual hD,DyadDegree.eventual hD] with b hb hk
  intro q hq hqb χ _ z hz ht j hj _ hN
  let k := u D b
  let N := 2^j
  obtain ⟨_,_,_,_,hl,hh,_,_,hr⟩ := hb
  obtain ⟨h₁,h₂,h₃⟩ := hk
  have hq' := NeZero.pos q
  have hle : 2^(start D b) ≤ N := pow_le_pow_right₀ (by decide) hj
  have hqN : q^40 ≤ N := calc
    _ ≤ (b^64)^40 := Nat.pow_le_pow_left hqb 40
    _ = b^2560 := by rw [← pow_mul]
    _ ≤ _ := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^12)).trans (hl.trans hle)
  have hn : 1 ≤ N := one_le_pow₀ (by decide)
  obtain ⟨r,hlo,hhi⟩ := length hq' hqN
  have hu : 2^(k^20) ≤ N := (pow_le_pow_right₀ (by decide) h₂).trans hle
  have hp : |z.im|^6 ≤ (N:ℝ)^k := by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using h₃ j hj _ ht
  have hc := h N q r k z.im h₁ hu (hh.trans hle) hq' hqN
    (by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using hN) hp hlo hhi
  have h40 : 2^(40*k) ≤ N := by
    have hk' : 40 ≤ k := by unfold k; omega
    refine le_trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ?_) hu
    exact (Nat.mul_le_mul_right k hk').trans
      ((sq k).symm.le.trans (pow_le_pow_right₀ (by omega) (by decide)))
  have hs : 0 ≤ z.re := by linarith [(abs_le.mp hz).1]
  obtain ⟨hl',hu',he'⟩ := DyadLoss.price hn h40 hlo hp
  have hd := DyadLoss.card hn h40 hc
  change ‖WideBlocks.total χ z N‖ ≤ 5*(N:ℝ)/(2:ℝ)^k
  rw [div_eq_mul_one_div]
  refine DyadAverage.bound χ hs (by positivity) (by positivity) hl' hu' hd ?_
  intro n hn' hn''
  refine row_bound (Finset.mem_Ioc.mp hn').1 hn he' (le_of_not_gt ?_)
  exact fun h' => hn'' (Finset.mem_filter.mpr ⟨hn',h'⟩)

theorem not_correct_ss (h : Count) (hm : SignedGoal.Minor) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  WideGoal.not_correct_ss (dyadic h) hm

end BPSW.DyadGoal

#check @BPSW.DyadGoal.length
#check @BPSW.DyadGoal.dyadic
#check @BPSW.DyadGoal.not_correct_ss
#print axioms BPSW.DyadGoal.length
#print axioms BPSW.DyadGoal.dyadic
#print axioms BPSW.DyadGoal.not_correct_ss
