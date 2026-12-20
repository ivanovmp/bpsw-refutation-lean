import BPSW.TerminalTheta

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalMoment


open BPSW.TerminalTheta

variable {N n i j w : ℕ} {δ : ℝ}

theorem mass (j : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w (j+1) (fun _ _ => 1) ≤ 24 := by
  filter_upwards [TerminalLimit.uniform j zero_lt_one,eventually_ge_atTop 2] with N h hn
  intro w
  have hh := h w (2*N) (by omega) le_rfl (by rw [one_mul])
  rw [one_pow,mul_one] at hh
  refine le_trans (TerminalMean.mono hn ?_) hh
  intro m hm l hl
  obtain ⟨hl',hu⟩ := Finset.mem_Ioc.mp hm
  obtain ⟨he,hp⟩ := (mem (by omega : 0 < m)).mp hl
  cases l with
  | nil => simp at he
  | cons q l =>
    rw [List.prod_cons] at hp
    have hq := Nat.pos_of_mul_pos_right (show 0 < q*l.prod by omega)
    rw [test,if_pos (show (q::l).tail.prod ≤ 2*N from
      (Nat.le_mul_of_pos_left _ hq).trans (hp.le.trans hu))]

theorem tail (j : ℕ) (hu : δ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ w i : ℕ, i < j+1 →
      μ N w (j+1) (event δ i) ≤ 24*(1-δ)^j := by
  filter_upwards [TerminalLimit.uniform j (sub_pos.mpr hu),eventually_ge_atTop 2] with N h hn
  intro w i hi
  obtain ⟨y,hy,hx,he,ha⟩ := major hn hu j
  have hz : 0 < j+1 := by omega
  have ht := TerminalMean.swap (N := N) (w := w) hi hz (event δ 0)
  refine le_trans (le_of_eq ?_) ((TerminalMean.mono hn ha).trans (h w y hy hx he))
  refine Eq.trans ?_ ht
  refine TerminalMean.congr fun m hm l hl => ?_
  have hp := ((mem ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1)).mp hl).1
  unfold event θ
  rw [TerminalSwap.entry (hi.trans_eq hp.symm) (hz.trans_eq hp.symm) (hz.trans_eq hp.symm),
    Equiv.swap_apply_right]

noncomputable def energy (n : ℕ) : Func := fun m l => ∑ i ∈ Finset.range n, θ i m l ^ 2

theorem second (j : ℕ) (hd : 0 < δ) (hu : δ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w (j+1) (energy (j+1)) ≤
      24*δ + (↑(j+1:ℕ):ℝ)*(24*(1-δ)^j) := by
  filter_upwards [mass j,tail j hu,eventually_ge_atTop 2] with N h ht hn
  intro w
  have he : μ N w (j+1) (energy (j+1)) ≤ μ N w (j+1)
      (fun m l => δ * 1 + ∑ i ∈ Finset.range (j+1), event δ i m l) := by
    refine TerminalMean.mono hn fun m hm l hl => ?_
    have hp : 1 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    rw [← total hp hl,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hl',hu'⟩ := TerminalTheta.range hp hl (Finset.mem_range.mp hi)
    by_cases h : δ ≤ θ i m l
    · rw [event,if_pos h]
      nlinarith only [mul_nonneg hd.le hl',mul_le_mul_of_nonneg_right hu' hl',hu']
    rw [event,if_neg h,add_zero,sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) hl'
  rw [TerminalMean.add,TerminalMean.mul,TerminalMean.sum] at he
  refine he.trans (add_le_add (by simpa only [mul_comm δ] using mul_le_mul_of_nonneg_left (h w) hd.le) ?_)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range (j+1)) (fun i hi => ht w i (Finset.mem_range.mp hi))

end BPSW.TerminalMoment

#check @BPSW.TerminalMoment.mass
#check @BPSW.TerminalMoment.tail
#check @BPSW.TerminalMoment.second
#print axioms BPSW.TerminalMoment.mass
#print axioms BPSW.TerminalMoment.tail
#print axioms BPSW.TerminalMoment.second
