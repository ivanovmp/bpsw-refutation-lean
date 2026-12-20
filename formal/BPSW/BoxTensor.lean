import BPSW.BoxWeight
import BPSW.BoxGram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.BoxTensor

private noncomputable def exactWeight (A : Finset ℕ) (k m : ℕ) : ℝ :=
  ∑ t : Slots A k, if base t = m then 1 else 0

private theorem exact_nonneg (A : Finset ℕ) (k m : ℕ) : 0 ≤ exactWeight A k m := by
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

private theorem exact_le (A : Finset ℕ) (k m : ℕ) : exactWeight A k m ≤ weight A k m := by
  rw [exactWeight, formula]
  apply Finset.sum_le_sum
  intro t _
  by_cases h : base t = m
  · simp [h]
  · rw [if_neg h]
    split <;> norm_num

private theorem base_lower {A : Finset ℕ} {k L : ℕ} (hL : ∀ q ∈ A, L ≤ q)
    (t : Slots A k) : L^k ≤ base t := by
  simpa [base] using (Finset.prod_le_prod' (s := Finset.univ) (f := fun _ : Fin k => L)
    (g := fun i => (t i).val) fun i _ => hL _ (t i).property)

private theorem paired {A : Finset ℕ} (k j u : ℕ) :
    weight A (k+j) u = ∑ t : Slots A k, ∑ s : Slots A j,
      if base t * base s ∣ u then (1 : ℝ) else 0 := by
  let f (z : Slots A k × Slots A j) : ℝ := if base z.1 * base z.2 ∣ u then 1 else 0
  rw [formula, ← Fintype.sum_prod_type f]
  apply Fintype.sum_equiv (Fin.appendEquiv k j).symm
  intro z
  have he : base z = base (fun i : Fin k => z (Fin.castAdd j i)) *
      base (fun i : Fin j => z (Fin.natAdd k i)) := Fin.prod_univ_add _
  change (if base z ∣ u then (1 : ℝ) else 0) = f ((Fin.appendEquiv k j).symm z)
  rw [he]
  rfl

private theorem pair_count {A : Finset ℕ} {Q x L k j u : ℕ} (hL : ∀ q ∈ A, L ≤ q)
    (hQk : Q^4 < L^k) (hQj : Q^4 < L^j) (hu : 0 < u) (hux : u ≤ x)
    (t : Slots A k) (s : Slots A j) :
    (∑ m ∈ Finset.Ioc (Q^4) x, ∑ n ∈ Finset.Ioc (Q^4) x,
      if base t = m ∧ base s ∣ n ∧ m*n = u then (1 : ℝ) else 0) =
      if base t * base s ∣ u then 1 else 0 := by
  let I := Finset.Ioc (Q^4) x
  by_cases hd : base t * base s ∣ u
  · let n₀ := u / base t
    have ht := hQk.trans_le (base_lower hL t)
    have hs := hQj.trans_le (base_lower hL s)
    have hm : base t ∣ u := (dvd_mul_right _ _).trans hd
    have he : base t * n₀ = u := Nat.mul_div_cancel' hm
    have hd' : base s ∣ n₀ := (Nat.dvd_div_iff_mul_dvd hm).mpr
      (by simpa only [mul_comm (base s) (base t)] using hd)
    have hn0 : 0 < n₀ := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
      omega
    have htm : base t ∈ I := Finset.mem_Ioc.mpr ⟨ht, (Nat.le_of_dvd hu hm).trans hux⟩
    have htn : n₀ ∈ I := Finset.mem_Ioc.mpr
      ⟨hs.trans_le (Nat.le_of_dvd hn0 hd'), (Nat.div_le_self _ _).trans hux⟩
    rw [if_pos hd, Finset.sum_eq_single (base t)]
    · rw [Finset.sum_eq_single n₀]
      · simp [hd', he]
      · intro n _ hn
        have hn' : base t*n ≠ u := fun h =>
          hn (Nat.eq_of_mul_eq_mul_left (by omega) (h.trans he.symm))
        simp [hn']
      · exact fun h => (h htn).elim
    · intro m _ hm'
      simp [Ne.symm hm']
    · exact fun h => (h htm).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro n _
    apply if_neg
    rintro ⟨rfl, hs, rfl⟩
    exact hd (Nat.mul_dvd_mul_left _ hs)

private theorem convolution {A : Finset ℕ} {Q x L k j u : ℕ} (hL : ∀ q ∈ A, L ≤ q)
    (hQk : Q^4 < L^k) (hQj : Q^4 < L^j) (hu : 0 < u) (hux : u ≤ x) :
    (∑ m ∈ Finset.Ioc (Q^4) x, ∑ n ∈ Finset.Ioc (Q^4) x,
      if m*n = u then exactWeight A k m * weight A j n else 0) = weight A (k+j) u := by
  let I := Finset.Ioc (Q^4) x
  let f (m n : ℕ) (t : Slots A k) (s : Slots A j) : ℝ :=
    if base t = m ∧ base s ∣ n ∧ m*n = u then 1 else 0
  have hexpand (m n : ℕ) :
      (if m*n = u then exactWeight A k m * weight A j n else 0) =
        ∑ t : Slots A k, ∑ s : Slots A j, f m n t s := by
    by_cases hmn : m*n = u
    · rw [if_pos hmn, exactWeight, formula, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ht : base t = m <;> by_cases hs : base s ∣ n <;> simp [f, hmn, ht, hs]
    · simp [f, hmn]
  change (∑ m ∈ I, ∑ n ∈ I, _) = _
  simp_rw [hexpand]
  calc
    _ = ∑ m ∈ I, ∑ t : Slots A k, ∑ s : Slots A j, ∑ n ∈ I, f m n t s := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
    _ = ∑ t : Slots A k, ∑ s : Slots A j, ∑ m ∈ I, ∑ n ∈ I, f m n t s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [paired]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      exact pair_count hL hQk hQj hu hux t s

/-- Apply the box Gram bound after splitting the slots and masking both factors. -/
theorem bound {A : Finset ℕ} (ha : Primes A) {k j x L C Q l : ℕ}
    (hL : ∀ q ∈ A, L ≤ q) (hL' : 1 < L) (hxC : x < L^(C+1)) (hC : 0 < C)
    (hQk : Q^4 < L^k) (hQj : Q^4 < L^j) (hx : 0 < x) (hQ : 0 < Q) (hl : x ≤ 2^l)
    (e : ℕ) :
    (∑ i ∈ packets Q Q (fun _ => False),
      ‖SievePrimitive.sum ((Finset.Icc 1 x).filter fun u => u.Coprime e)
        (weight A (k+j)) i‖) ≤ 6 * ((C : ℝ)^(k+j))^2 * (x : ℝ) * ((l : ℝ)+1)^3 := by
  let mask (f : ℕ → ℝ) (u : ℕ) := if u.Coprime e then f u else 0
  let a := mask (exactWeight A k)
  let b := mask (weight A j)
  let w := mask (weight A (k+j))
  let I := Finset.Ioc (Q^4) x
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hab (n : ℕ) (hn : n ∈ I) : |a n| ≤ (C : ℝ)^(k+j) ∧ |b n| ≤ (C : ℝ)^(k+j) := by
    obtain ⟨hn0, hnx⟩ := Finset.mem_Ioc.mp hn
    by_cases he : n.Coprime e
    · have hb₀ : 0 ≤ weight A j n := by unfold weight; positivity
      simp only [a, b, mask, if_pos he, abs_of_nonneg (exact_nonneg A k n), abs_of_nonneg hb₀]
      exact ⟨(exact_le A k n).trans ((cap ha hL hL' hxC (by omega) hnx k).trans
          (pow_le_pow_right₀ hC1 (show k ≤ k+j by omega))),
        (cap ha hL hL' hxC (by omega) hnx j).trans
          (pow_le_pow_right₀ hC1 (show j ≤ k+j by omega))⟩
    · simp only [a, b, mask, if_neg he, abs_zero]
      exact ⟨by positivity, by positivity⟩
  have hw (u : ℕ) (hu : u ∈ Finset.Icc 1 x) : w u =
      ∑ m ∈ I, ∑ n ∈ I, if m*n = u then a m*b n else 0 := by
    have hpoint (m n : ℕ) :
        (if m*n = u then a m*b n else 0) =
          if u.Coprime e then (if m*n = u then exactWeight A k m * weight A j n else 0) else 0 := by
      by_cases hmn : m*n = u
      · rw [if_pos hmn, if_pos hmn, ← hmn]
        have he : (m*n).Coprime e ↔ m.Coprime e ∧ n.Coprime e := Nat.coprime_mul_iff_left
        by_cases hm : m.Coprime e
        · by_cases hn : n.Coprime e
          · simp only [a, b, mask, if_pos hm, if_pos hn, if_pos (he.mpr ⟨hm, hn⟩)]
          · simp only [a, b, mask, if_pos hm, if_neg hn, if_neg (fun h => hn (he.mp h).2), mul_zero]
        · simp only [a, mask, if_neg hm, if_neg (fun h => hm (he.mp h).1), zero_mul]
      · simp [hmn]
    simp_rw [hpoint]
    by_cases he : u.Coprime e
    · simp only [w, mask, if_pos he]
      exact (convolution hL hQk hQj (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hu).2).symm
    · simp only [w, mask, if_neg he, Finset.sum_const_zero]
  have hsum (i : Packet) :
      SievePrimitive.sum ((Finset.Icc 1 x).filter fun u => u.Coprime e) (weight A (k+j)) i =
        SievePrimitive.sum (Finset.Icc 1 x) w i := by
    simp only [SievePrimitive.sum, Finset.sum_filter, w, mask]
    apply Finset.sum_congr rfl
    intro u _
    by_cases he : u.Coprime e
    · rw [if_pos he, if_pos he]
    · rw [if_neg he, if_neg he, Complex.ofReal_zero, zero_mul]
  simp_rw [hsum]
  exact BoxGram.bound hx hQ hl (by positivity) w a b hab hw

end BPSW.BoxTensor

#check @BPSW.BoxTensor.bound
#print axioms BPSW.BoxTensor.bound
