import BPSW.DyadGoal

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.DyadFixed


open Filter BPSW.WideLate BPSW.DyadPhase BPSW.DyadGoal

def Count : Prop := ∀ j q r k : ℕ, ∀ t : ℝ,
  2^20 ≤ k → k^20 ≤ j → j < 2^k → r ≤ j → 6^200 ≤ 2^j → 1 ≤ q → q^40 ≤ 2^j →
  (2:ℝ)^j ≤ |t|^3 → |t|^6 ≤ ((2:ℝ)^j)^k →
  (q*2^r)^5 ≤ (2^j)^4 → (2^j)^4 < (2*q*2^r)^5 →
    ((exceptional (2^j) q (2^r) k t).card:ℝ) ≤ (2:ℝ)^j * (1/(2:ℝ)^k)

private theorem late {b D j : ℕ} (hD : 1 ≤ D) (hj : j ≤ 5*b) : j < 2^(u D b) := by
  have he : b < 2^ell b := by
    simpa only [ell,add_comm 1] using Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) b
  have hc : 1 ≤ C D := by unfold C; omega
  have hl : 1 ≤ ell b := by unfold ell; omega
  have hk : ell b + 3 ≤ u D b := calc
    _ ≤ 128*ell b := by omega
    _ ≤ _ := Nat.mul_le_mul (by omega : 128 ≤ 128*C D) (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hk)
  rw [pow_add]
  omega

theorem dyadic (h : Count) : WideGoal.Dyadic := by
  intro D hD
  filter_upwards [WideLate.eventual hD,DyadDegree.eventual hD] with b hb hk
  intro q hq hqb χ _ z hz ht j hj hj' hN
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
  have hp : |z.im|^6 ≤ (N:ℝ)^k := by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using h₃ j hj _ ht
  have hu : 2^(k^20) ≤ N := (pow_le_pow_right₀ (by decide) h₂).trans hle
  have h40 : 2^(40*k) ≤ N := by
    have hk' : 40 ≤ k := by unfold k; omega
    refine le_trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ?_) hu
    exact (Nat.mul_le_mul_right k hk').trans
      ((sq k).symm.le.trans (pow_le_pow_right₀ (by omega) (by decide)))
  have hs : 0 ≤ z.re := by linarith [(abs_le.mp hz).1]
  obtain ⟨hl',hu',he'⟩ := DyadLoss.price hn h40 hlo hp
  have hrj : r ≤ j := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ hq').trans hl')
  have hd : ((exceptional N q (2^r) k z.im).card:ℝ) ≤ N*(1/(2:ℝ)^k) := by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using h j q r k z.im h₁ (h₂.trans hj)
      (late hD hj') hrj (hh.trans hle) hq' hqN hN (h₃ j hj _ ht) hlo hhi
  change ‖WideBlocks.total χ z N‖ ≤ 5*(N:ℝ)/(2:ℝ)^k
  rw [div_eq_mul_one_div]
  refine DyadAverage.bound χ hs (by positivity) (by positivity) hl' hu' hd ?_
  intro n hn' hn''
  refine row_bound (Finset.mem_Ioc.mp hn').1 hn he' (le_of_not_gt ?_)
  exact fun h' => hn'' (Finset.mem_filter.mpr ⟨hn',h'⟩)

theorem not_correct_ss (h : Count) (hm : SignedGoal.Minor) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  WideGoal.not_correct_ss (dyadic h) hm

end BPSW.DyadFixed

#check @BPSW.DyadFixed.dyadic
#check @BPSW.DyadFixed.not_correct_ss
#print axioms BPSW.DyadFixed.dyadic
#print axioms BPSW.DyadFixed.not_correct_ss
