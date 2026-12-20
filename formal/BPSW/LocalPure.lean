import BPSW.LocalCompression
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.LocalPure

open LocalJoin LocalCompression
variable {α ι P : Type*} [CommGroup P]

noncomputable def err (B : Finset α) (f : α → P →* ℂ) (z : P) : ℝ :=
  ∑ i ∈ B, ‖1 - f i z‖ ^ 2

private theorem product_dist (s : Finset P) (f : P →* ℂ) (hf : ∀ z, ‖f z‖ = 1) :
    ‖1 - f (∏ z ∈ s, z)‖ ≤ ∑ z ∈ s, ‖1 - f z‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z s hz ih =>
    rw [Finset.prod_insert hz, map_mul, Finset.sum_insert hz]
    calc
      _ = ‖(1 - f z) + f z * (1 - f (∏ y ∈ s, y))‖ := by congr 1; ring
      _ ≤ ‖1 - f z‖ + ‖f z * (1 - f (∏ y ∈ s, y))‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, hf, one_mul]; exact add_le_add le_rfl ih

theorem err_prod (B : Finset α) (f : α → P →* ℂ) (hf : ∀ i ∈ B, ∀ z, ‖f i z‖ = 1)
    (s : Finset P) {e : ℝ} (hs : ∀ z ∈ s, err B f z ≤ e) :
    err B f (∏ z ∈ s, z) ≤ (s.card : ℝ)^2 * e := by
  calc
    _ ≤ ∑ i ∈ B, (s.card : ℝ) * ∑ z ∈ s, ‖1 - f i z‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (product_dist s (f i) (hf i hi)) 2).trans ?_
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
        (fun z => ‖1 - f i z‖)
    _ = (s.card : ℝ) * ∑ z ∈ s, err B f z := by
      rw [← Finset.mul_sum, Finset.sum_comm]; rfl
    _ ≤ (s.card : ℝ) * ∑ _z ∈ s, e :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]

variable {U : ι → Type*} [∀ i, CommGroup (U i)] [∀ i, Finite (U i)]

/-- A bound for individual words at the enlarged tolerance controls
the product of all local least common multiples at the original tolerance. -/
theorem capacity_le (I : Finset ι) (π : ∀ i, P →* U i)
    (B : Finset α) (f : α → P →* ℂ) (hf : ∀ i ∈ B, ∀ z, ‖f i z‖ = 1)
    (S : Finset P) {e : ℝ} (he : 0 ≤ e) (hs : ∀ z ∈ S, err B f z ≤ e)
    (N W : ℕ) (hN : (∏ i ∈ I, Nat.card (U i)) ≤ 2 ^ N)
    (hW : ∀ z, err B f z ≤ (N : ℝ)^2 * e → (∏ i ∈ I, orderOf (π i z)) ≤ W) :
    capacity I S (fun i z => π i z) ≤ W ^ 2 := by
  let u := fun (i : ι) (z : P) => π i z
  obtain ⟨J, hJ, hsmall, hbig⟩ := short_product I S u
  have hc : capacity I S u ≤ ∏ i ∈ I, Nat.card (U i) :=
    Nat.le_of_dvd (Finset.prod_pos fun _ _ => Nat.card_pos) (capacity_dvd_card I S u)
  have hn : J.card ≤ N := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hsmall.trans (hc.trans hN))
  have h := err_prod B f hf J (fun z hz => hs z (hJ hz))
  have hbound := hW _ (h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) _) he))
  simp only [map_prod] at hbound
  exact hbig.trans (Nat.pow_le_pow_left hbound 2)

end BPSW.LocalPure
#check @BPSW.LocalPure.err_prod
#print axioms BPSW.LocalPure.err_prod
#check @BPSW.LocalPure.capacity_le
#print axioms BPSW.LocalPure.capacity_le
