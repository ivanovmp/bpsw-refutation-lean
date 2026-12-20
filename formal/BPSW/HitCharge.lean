import BPSW.HitPool
import BPSW.HitCoins

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.HitOverlap BPSW.HitSpread BPSW.HitPool BPSW.HitCoins

namespace BPSW.HitCharge

variable {ι : Type*}

theorem links_sum (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ)
    {D : ℕ} (h : ∀ i ∈ I, (w i).card ≤ D) :
    (∑ r ∈ S, links I w r) ≤ I.card * D := by
  calc
    _ = ∑ r ∈ S, ∑ i ∈ I, if r ∈ w i then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter]
      simp [links,fibre]
      congr 2
    _ = ∑ i ∈ I, ∑ r ∈ S, if r ∈ w i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ I, D := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      exact (Finset.card_le_card (show S.filter (fun r => r ∈ w i) ⊆ w i from
        fun r hr => (Finset.mem_filter.mp hr).2)).trans (h i hi)
    _ = _ := by simp

theorem single (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    {D : ℕ} (h : ∀ i ∈ I, (w i).card ≤ D) {α : ℝ} (ha : 0 < α)
    (hp : ∀ r ∈ S, α * links I w r ≤ p r) :
    (∑ r ∈ S, (links I w r : ℝ)^2 * (1 / p r)) ≤ I.card * (D : ℝ) / α := by
  calc
    _ ≤ ∑ r ∈ S, (links I w r : ℝ) / α := by
      refine Finset.sum_le_sum fun r hr => ?_
      by_cases hz : links I w r = 0
      · simp [hz]
      have hpos : (0:ℝ) < links I w r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      have hh := hp r hr
      have ht := (mul_pos ha hpos).trans_le hh
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ ht ha]
      nlinarith only [mul_le_mul_of_nonneg_left hh hpos.le]
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast links_sum S I w h) ha.le

theorem private_coins (w : ι → Finset ℕ) (p : ℕ → ℝ) (ρ : ℝ) {i j : ι} (h : i ≠ j) :
    term (labels w) (prob w p ρ) i j = term w p i j := by
  unfold term
  rw [show (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat from Subsingleton.elim _ _]
  have hi : Function.Injective (Sum.inl : ℕ → ℕ ⊕ ι) := Sum.inl_injective
  have he := inter w h
  convert_to ((labels w i ∩ labels w j).card : ℝ) /
    (∏ r ∈ labels w i ∩ labels w j, prob w p ρ r) = _ using 1
  · congr 6 <;> exact Subsingleton.elim _ _
  rw [he,Finset.card_image_of_injective _ hi,Finset.prod_image hi.injOn]
  rfl

noncomputable def budget (I : Finset ι) (w : ι → Finset ℕ) (D : ℕ) (ρ α η : ℝ) :=
  I.card * ((↑(D+1 : ℕ) : ℝ) * ρ) + ρ^2 * (I.card * (D : ℝ) / α + D * η^2 * overlap I w)

theorem charge (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    {D : ℕ} (h : ∀ i ∈ I, w i ⊆ S) (hd : ∀ i ∈ I, (w i).card ≤ D)
    {ρ α η : ℝ} (hρ : 0 < ρ) (ha : 0 < α) (he : 0 ≤ η) (he' : η ≤ 1)
    (hp : ∀ r ∈ S, α * links I w r ≤ p r)
    (hl : ∀ i ∈ I, ∀ r ∈ w i, 1 / p r ≤ η * r)
    (hc : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r) :
    spread (bits S I) (labels w) I (prob w p ρ) ≤ budget I w D ρ α η := by
  have hp0 (r) (hr : r ∈ S) : 0 ≤ p r := le_trans (by positivity) (hp r hr)
  have hh := HitPool.bound S I w p h he he' hp0 hl hd
  refine le_trans (spread_le _ I _ _ (fun i hi => subset S I w i hi (h i hi)) hρ
    (fun i hi => marginal w p i hρ (hc i hi)) (D+1) (fun i hi => width w i (hd i hi))) ?_
  unfold budget
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine le_trans ?_ (hh.trans (add_le_add (single S I w p hd ha hp) le_rfl))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_)
  exact private_coins w p ρ (Finset.mem_erase.mp hj).1.symm

end BPSW.HitCharge

#check @BPSW.HitCharge.links_sum
#check @BPSW.HitCharge.single
#check @BPSW.HitCharge.private_coins
#check @BPSW.HitCharge.charge
#print axioms BPSW.HitCharge.links_sum
#print axioms BPSW.HitCharge.single
#print axioms BPSW.HitCharge.private_coins
#print axioms BPSW.HitCharge.charge
