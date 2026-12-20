import BPSW.ScoreModel
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Coprime.Lemmas

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.ScoreFree

private theorem multiples (Y d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 Y).filter (fun v => d ∣ v)).card : ℝ) ≤ (Y : ℝ) / d := by
  have hc : ((Finset.Icc 1 Y).filter (fun v => d ∣ v)).card ≤ Y / d := by
    calc
      _ ≤ (Finset.Icc 1 (Y / d)).card := by
        apply Finset.card_le_card_of_injOn (fun v => v / d)
        · intro v hv
          obtain ⟨hI, hvd⟩ := Finset.mem_filter.mp hv
          obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hI
          exact Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd hl hvd) hd, Nat.div_le_div_right hh⟩
        · intro v hv w hw he
          simpa only [Nat.div_mul_cancel (Finset.mem_filter.mp hv).2,
            Nat.div_mul_cancel (Finset.mem_filter.mp hw).2] using
            congrArg (fun t => t * d) he
      _ = _ := by simp
  refine (Nat.cast_le.mpr hc).trans ?_
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).2
  exact_mod_cast Nat.div_mul_le_self Y d

private theorem modulus_dvd {V : Finset ℕ} (hp : Primes V) {v : ℕ}
    (hv : ∀ q ∈ V, q ∣ v) : modulus V ∣ v := by
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hP q hQ hn
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hp p hP) (hp q hQ)).mpr hn)
  · intro q hQ
    exact Int.natCast_dvd_natCast.mpr (hv q hQ)

private noncomputable def piece (v q : ℕ) : ℝ :=
  if q ∣ v then 6 / (q : ℝ) else 0

private theorem piece_prod {V : Finset ℕ} (hp : Primes V) (v : ℕ) :
    (∏ q ∈ V, piece v q) = if modulus V ∣ v then ∏ q ∈ V, 6 / (q : ℝ) else 0 := by
  by_cases hv : modulus V ∣ v
  · rw [if_pos hv]
    apply Finset.prod_congr rfl
    intro q hq
    have hqd : q ∣ v := (Finset.dvd_prod_of_mem id hq).trans hv
    simp [piece, hqd]
  · rw [if_neg hv]
    have hn : ∃ q ∈ V, ¬ q ∣ v := by
      by_contra! h
      exact hv (modulus_dvd hp h)
    obtain ⟨q, hq, hn⟩ := hn
    exact Finset.prod_eq_zero hq (by simp [piece, hn])

private theorem subset_sum {V : Finset ℕ} (hp : Primes V) (Y : ℕ) :
    (∑ v ∈ Finset.Icc 1 Y, ∏ q ∈ V, piece v q) ≤
      (Y : ℝ) * ∏ q ∈ V, 6 / (q : ℝ)^2 := by
  have hpos : 0 < modulus V := Finset.prod_pos fun q hq => (hp q hq).pos
  have hweight : 0 ≤ ∏ q ∈ V, 6 / (q : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
  calc
    _ = (((Finset.Icc 1 Y).filter (fun v => modulus V ∣ v)).card : ℝ) *
        ∏ q ∈ V, 6 / (q : ℝ) := by
      simp_rw [piece_prod hp]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Y : ℝ) / (modulus V : ℝ)) * ∏ q ∈ V, 6 / (q : ℝ) :=
      mul_le_mul_of_nonneg_right (multiples Y (modulus V) hpos) hweight
    _ = (Y : ℝ) * ((∏ q ∈ V, 6 / (q : ℝ)) / (modulus V : ℝ)) := by ring
    _ = _ := by
      congr 1
      rw [Nat.cast_prod, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun q _ => by ring

private theorem reciprocal_sum (n : ℕ) :
    (∑ q ∈ Finset.Ioc 1 (n+1), (1 : ℝ) / (q : ℝ)^2) ≤ 1 - 1 / (↑(n+1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (show 1 ≤ n+1 by omega)]
    let x := (↑(n+1 : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x+1 := by positivity
    have hstep : 1 / (x+1)^2 ≤ 1 / x - 1 / (x+1) := by
      calc
        _ ≤ 1 / (x*(x+1)) := by
          apply one_div_le_one_div_of_le (mul_pos hx hx')
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by linarith) hx'.le
        _ = _ := by
          field_simp
          ring
    change (∑ q ∈ Finset.Ioc 1 (n+1), (1 : ℝ)/(q : ℝ)^2) ≤ 1 - 1 / x at ih
    rw [show (↑(n+1+1 : ℕ) : ℝ) = x+1 by simp [x]]
    linarith only [ih, hstep]

private theorem euler {S : Finset ℕ} (hp : Primes S) :
    (∏ q ∈ S, (1 + 6 / (q : ℝ)^2)) ≤ Real.exp 6 := by
  let n := S.sup id
  have hsub : S ⊆ Finset.Ioc 1 (n+1) :=
    fun q hq => Finset.mem_Ioc.mpr
      ⟨(hp q hq).one_lt, (Finset.le_sup (f := id) hq).trans (Nat.le_succ n)⟩
  have hs : (∑ q ∈ S, 1 / (q : ℝ)^2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      ((reciprocal_sum n).trans (sub_le_self _ (by positivity)))
  refine (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [show (∑ q ∈ S, 6 / (q : ℝ)^2) = 6 * ∑ q ∈ S, 1 / (q : ℝ)^2 by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring]
  linarith

/-- Average the score price over all positive integers in the interval. -/
theorem bound {S : Finset ℕ} (hp : Primes S) (Y : ℕ) :
    (∑ v ∈ Finset.Icc 1 Y, ScoreModel.price S v) ≤ (Y : ℝ) * Real.exp 6 := by
  have hexpand (v : ℕ) : ScoreModel.price S v = ∑ V ∈ S.powerset, ∏ q ∈ V, piece v q := by
    calc
      _ = ∏ q ∈ S, (1 + piece v q) := by
        exact Finset.prod_congr rfl fun q _ => by
          unfold ScoreModel.factor piece
          split_ifs <;> simp
      _ = _ := Finset.prod_one_add S
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ V ∈ S.powerset, (Y : ℝ) * ∏ q ∈ V, 6 / (q : ℝ)^2 :=
      Finset.sum_le_sum fun V hV => subset_sum (fun q hq => hp q (Finset.mem_powerset.mp hV hq)) Y
    _ = (Y : ℝ) * ∏ q ∈ S, (1 + 6 / (q : ℝ)^2) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (euler hp) (Nat.cast_nonneg _)

end BPSW.ScoreFree

#check @BPSW.ScoreFree.bound
#print axioms BPSW.ScoreFree.bound
