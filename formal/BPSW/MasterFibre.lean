import BPSW.MasterLower
import BPSW.MasterStages

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterFibre

open MasterPivot MasterLower MasterStages

variable {ι G H : Type*} [CommGroup G] [Fintype G] [CommGroup H] {n d : ℕ}

omit [Fintype G] in
private theorem expand (χ : Fin n → AddChar (Additive G) ℂ)
    (η : Fin n → H) (c : Fin n → ℂ) (u : G) (v : H →* ℂ) (e : Fin n → Fin d) :
    (∏ i, (c i * χ i (Additive.ofMul u) * v (η i)) ^ (e i).val) =
      (∏ i, c i ^ (e i).val) * word χ e (Additive.ofMul u) * v (word η e) := by
  simp only [word, mul_pow, Finset.prod_mul_distrib, AddChar.prod_apply,
    AddChar.pow_apply, map_prod, map_pow]

/-- On one fibre of the product of the extra characters, the normalized
values differ only by a unit scalar and the retained character ratio. -/
theorem cancel_extra (b : ι → G) (v : ι → H →* ℂ) (χ : Fin n → AddChar (Additive G) ℂ)
    (η : Fin n → H) (c : Fin n → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (e f : Fin n → Fin d) (hef : word η e = word η f) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ j,
      (word χ e / word χ f) (Additive.ofMul (b j)) *
        (∏ i, (c i * χ i (Additive.ofMul (b j)) * v j (η i)) ^ (f i).val) =
      a * (∏ i, (c i * χ i (Additive.ofMul (b j)) * v j (η i)) ^ (e i).val) := by
  let C (g : Fin n → Fin d) := ∏ i, c i ^ (g i).val
  have hn (g : Fin n → Fin d) : ‖C g‖ = 1 := by
    simp [C, norm_prod, norm_pow, hc]
  refine ⟨C f / C e, by rw [norm_div, hn, hn, div_one], ?_⟩
  intro j
  have he : C e ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hf : word χ f (Additive.ofMul (b j)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; exact one_ne_zero)
  rw [expand χ η c (b j) (v j) f, expand χ η c (b j) (v j) e,
    hef, AddChar.div_apply']
  change _ * (C f * _ * _) = _ * (C e * _ * _)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_right_comm _ (C f), div_mul_cancel₀ _ hf, div_mul_cancel₀ _ he]
  exact congrArg (fun z : ℂ => z * v j (word η f)) (mul_comm _ _)

variable [Fintype ι]

/-- Row data including a factorization of the full evaluations, with
an explicit total error budget, give a certificate for MasterLower. -/
theorem of_rows (b : ι → G) (v : ι → H →* ℂ) (χ : Fin n → AddChar (Additive G) ℂ)
    (η : Fin n → H) (c : Fin n → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (hv : ∀ i j, ‖v j (η i)‖ = 1)
    {K : Fin n → Type*} [∀ i, CommGroup (K i)]
    (π : ∀ i, AddChar (Additive G) ℂ →* K i)
    (hord : ∀ i, d ≤ orderOf (π i (χ i)))
    (htri : ∀ i j, i < j → π i (χ j) = 1)
    (hsmall : 4 * (d : ℝ) *
      (∑ i, ∑ j, ‖c i * χ i (Additive.ofMul (b j)) * v j (η i) - 1‖) ≤ Fintype.card ι) :
    Nonempty (PivotData b n d H K) := by
  refine ⟨⟨χ, π, hord, htri, word η,
    fun i j => c i * χ i (Additive.ofMul (b j)) * v j (η i),
    ?_, hsmall, cancel_extra b v χ η c hc⟩⟩
  intro i j
  rw [norm_mul, norm_mul, hc, AddChar.norm_apply, hv, one_mul, one_mul]

end BPSW.MasterFibre

#check @BPSW.MasterFibre.cancel_extra
#print axioms BPSW.MasterFibre.cancel_extra
#check @BPSW.MasterFibre.of_rows
#print axioms BPSW.MasterFibre.of_rows
