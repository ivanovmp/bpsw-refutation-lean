import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped Classical

namespace BPSW.MinorLocalLine

private def zeros {p : ℕ} [NeZero p] (α β : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun z => z.1*α + z.2*β = 0

private theorem zero_card_left {p : ℕ} [NeZero p] [Fact p.Prime]
    (α β : ZMod p) (hα : α ≠ 0) : (zeros α β).card = p := by
  let f (d : ZMod p) := (-(d*β)/α, d)
  have hf : Function.Injective f := fun _ _ he => congrArg (fun z : ZMod p × ZMod p => z.2) he
  have he : zeros α β = Finset.univ.image f := by
    ext w
    simp only [zeros, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hw
      refine ⟨w.2, Prod.ext ?_ rfl⟩
      apply (div_eq_iff hα).mpr
      linear_combination -hw
    · rintro ⟨d, rfl⟩
      change (-(d*β)/α)*α+d*β = 0
      rw [div_mul_cancel₀ _ hα, neg_add_cancel]
  rw [he, Finset.card_image_of_injective _ hf, Finset.card_univ, ZMod.card]

private theorem zero_card {p : ℕ} [NeZero p] [Fact p.Prime] (α β : ZMod p)
    (h : α ≠ 0 ∨ β ≠ 0) : (zeros α β).card = p := by
  rcases h with hα | hβ
  · exact zero_card_left α β hα
  · have he : (zeros α β).card = (zeros β α).card := by
      apply Finset.card_bijective Prod.swap Prod.swap_bijective
      intro x
      simp [zeros, add_comm]
    exact he.trans (zero_card_left β α hβ)

theorem card {p : ℕ} (hp : p.Prime) (α β : ZMod p) (h : α ≠ 0 ∨ β ≠ 0) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1*α + z.2*β ≠ 0)).card =
      p*(p-1) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hh : p + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun z => z.1*α + z.2*β ≠ 0)).card = p*p := by
    have he := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (fun z => z.1*α + z.2*β = 0)
    change (zeros α β).card + _ = _ at he
    simpa only [zero_card α β h, Finset.card_univ, Fintype.card_prod, ZMod.card] using he
  rw [Nat.mul_sub, mul_one, ← hh, Nat.add_sub_cancel_left]

private theorem solution {p : ℕ} [Fact p.Prime] (α β u c s d : ZMod p) (h : s*α+d*β ≠ 0) :
    ∃! t : ZMod p, (u+t*s)*α+(c+t*d)*β = 0 := by
  let A := u*α+c*β
  let B := s*α+d*β
  have hB : B ≠ 0 := h
  have he (t : ZMod p) : (u+t*s)*α+(c+t*d)*β = A+t*B := by unfold A B; ring
  refine ⟨-A/B, ?_, ?_⟩
  · simp only [he, div_mul_cancel₀ _ hB, add_neg_cancel]
  · intro t ht
    have ht' : A+t*B = 0 := by simpa only [he] using ht
    apply (eq_div_iff hB).mpr
    linear_combination ht'

theorem exists_iff {p : ℕ} (hp : p.Prime) {α β u c s d : ZMod p}
    (h : α ≠ 0 ∨ β ≠ 0) (hd : u*d-s*c = 1) :
    (∃ t : ZMod p, (u+t*s)*α+(c+t*d)*β = 0) ↔ s*α+d*β ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨t, ht⟩ hb
    have ha : u*α+c*β = 0 := by
      linear_combination ht - t*hb
    have hα : α = 0 := by linear_combination d*ha - c*hb - α*hd
    have hβ : β = 0 := by linear_combination u*hb - s*ha - β*hd
    exact h.elim (fun hn => hn hα) (fun hn => hn hβ)
  · intro hne
    exact (solution α β u c s d hne).exists

theorem exists_unique_iff {p : ℕ} (hp : p.Prime) {α β u c s d : ZMod p}
    (h : α ≠ 0 ∨ β ≠ 0) (hd : u*d-s*c = 1) :
    (∃! t : ZMod p, (u+t*s)*α+(c+t*d)*β = 0) ↔ s*α+d*β ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ⟨fun he => (exists_iff hp h hd).mp he.exists, solution α β u c s d⟩

end BPSW.MinorLocalLine

#check @BPSW.MinorLocalLine.card
#check @BPSW.MinorLocalLine.exists_iff
#check @BPSW.MinorLocalLine.exists_unique_iff
#print axioms BPSW.MinorLocalLine.card
#print axioms BPSW.MinorLocalLine.exists_iff
#print axioms BPSW.MinorLocalLine.exists_unique_iff
