import BPSW.RoughSize

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldPrimeList

open NegFifteenClass NegFifteenSupport NegFifteenPhysical OldProjection OldPowerImage
open LocalImage OldGap RoughSize

theorem union_bounds {p : ℝ} {L : ℕ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hL : 0 < L) :
    p ≤ 1 - (1-p)^L ∧ 1 - (1-p)^L ≤ (L : ℝ)*p := by
  have hh : ∀ i : ℕ, 1 - (1-p)^i ≤ (i : ℝ)*p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hu : (1-p)^i ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (show 1-p ≤ 1 by linarith)
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right hu hp]
  refine ⟨?_, hh L⟩
  have h := pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (show 1-p ≤ 1 by linarith)
    (show 1 ≤ L from hL)
  rw [pow_one] at h
  linarith

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}
  [NeZero d] [NeZero Q]

/-- The arithmetic prime lists suffice with two uniform numerical
inequalities. They need no dependence on the loss from the maximizing
class, nor on the size of the particular quotient it uses. -/
theorem of_eligible (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (t E L W total k Y : ℕ) (p q e : ℝ)
    (he : 0 ≤ e) (hes : e ≤ B.card) (hs : 0 < B.card)
    (hp : 0 < p) (hp1 : p ≤ 1) (hL : 0 < L) (hE : 0 < E)
    (heq : q = 1 - (1-p)^L) (hpL : (L : ℝ)*p ≤ 1/2)
    (hcoll : 64 * L * (B.card : ℝ) * (p * (E : ℝ)^k)^2 ≤ 1)
    (hlog : ((L : ℝ) + 1) * Real.log (2 * ((d * (Q * Y) : ℕ) : ℝ)) < p*e/4)
    (hrough : ∀ a ∈ T, Squarefree (R a) ∧ (R a).primeFactors.card ≤ k ∧ R a ≤ Y)
    (hlift : ∀ a ∈ T, ∀ i ∈ B, (r a i : ZMod (R a)) = i)
    (hlists : ∀ (m : ι → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ W^2 →
      let K := localImage ρ m
      (powerImage K E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} →
      ∀ g : oldGroup (ZMod d)ˣ K E, Odd (orderOf (g ^ L)) →
        (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) →
        ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U, Eligible B t a (R a) K E (g ^ L)) :
    primeLists ρ B T u v R r t E L W total p q e := by
  intro m hm hmW K hindex g t₀ hodd hrep hloss
  obtain ⟨U, hU, hnum, ha⟩ := hlists m hm hmW hindex g hodd hrep
  obtain ⟨hpq, hq⟩ := union_bounds hp.le hp1 hL
  rw [← heq] at hpq hq
  refine ⟨U, hU, hnum, ?_⟩
  intro a hin
  obtain ⟨hsq, hk, hy⟩ := hrough a (hU hin)
  refine ⟨hlift a (hU hin), ha a hin, gap_of_bounds B K L t₀ E hp hpq (hq.trans hpL)
    he hs hes hloss ?_ ?_⟩
  · have hc : (Fintype.card (lateGroup (ZMod (R a))ˣ E) : ℝ) ≤ (E : ℝ)^k := by
      exact_mod_cast late_card hsq hk hE
    refine le_trans ?_ hcoll
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hc hp.le) _) (by positivity)
  · have hc : Fintype.card (V d Q (R a)) ≤ d * (Q * Y) :=
      (ambient_card d Q (R a)).trans (Nat.mul_le_mul_left d (Nat.mul_le_mul_left Q hy))
    have hc' : (Fintype.card (V d Q (R a)) : ℝ) ≤ ((d * (Q * Y) : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hpos : 0 < Fintype.card (V d Q (R a)) := Fintype.card_pos
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hc' (by norm_num))) (by positivity)) hlog

end BPSW.OldPrimeList
#check @BPSW.OldPrimeList.union_bounds
#print axioms BPSW.OldPrimeList.union_bounds
#check @BPSW.OldPrimeList.of_eligible
#print axioms BPSW.OldPrimeList.of_eligible
