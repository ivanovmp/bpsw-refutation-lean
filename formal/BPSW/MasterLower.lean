import BPSW.MasterNear

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterLower

open MasterPivot MasterNear MasterEnergy

variable {ι G : Type*} [Fintype ι] [CommGroup G] [Fintype G] {n d : ℕ}

/-- A certificate for the lower bound. The discarded coordinates are allowed
to depend on the exponents. The test only compares words in the same fibre. -/
structure PivotData (b : ι → G) (n d : ℕ) (H : Type*) (K : Fin n → Type*)
    [∀ i, CommGroup (K i)] where
  χ : Fin n → AddChar (Additive G) ℂ
  π : ∀ i, AddChar (Additive G) ℂ →* K i
  ord : ∀ i, d ≤ orderOf (π i (χ i))
  tri : ∀ i j, i < j → π i (χ j) = 1
  discard : (Fin n → Fin d) → H
  z : Fin n → ι → ℂ
  unit : ∀ i j, ‖z i j‖ = 1
  small : 4 * (d : ℝ) * (∑ i, ∑ j, ‖z i j - 1‖) ≤ Fintype.card ι
  fibre : ∀ e f, discard e = discard f → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ j,
    (word χ e / word χ f) (Additive.ofMul (b j)) * (∏ i, z i j ^ (f i).val) =
      c * (∏ i, z i j ^ (e i).val)

/-- Each recovered character contributes to exactly the set counted in
the finite upper moment bound. -/
theorem pivot_count_le (b : ι → G) {H : Type*} [Fintype H]
    {K : Fin n → Type*} [∀ i, CommGroup (K i)] (h : PivotData b n d H K) :
    d ^ n ≤ Fintype.card H * (Finset.univ.filter fun χ : AddChar (Additive G) ℂ =>
      (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b χ‖).card := by
  apply card_of_pivot_differences h.χ h.π h.ord h.tri h.discard
  intro e f hef
  obtain ⟨c, hc, heq⟩ := h.fibre e f hef
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    quotient_large_mean h.z h.unit h.small e f
      (fun j => (word h.χ e / word h.χ f) (Additive.ofMul (b j))) c hc heq⟩

end BPSW.MasterLower

#check @BPSW.MasterLower.pivot_count_le
#print axioms BPSW.MasterLower.pivot_count_le
