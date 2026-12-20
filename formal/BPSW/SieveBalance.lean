import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.LinearCombination

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.SieveBalance

private theorem exists_ne_one {U : Type*} [Monoid U] (ψ : U →* ℂ) (hψ : ψ ≠ 1) :
    ∃ x, ψ x ≠ 1 := by
  by_contra! h
  exact hψ (DFunLike.ext _ _ fun x => h x)

private theorem sum_nontrivial {U : Type*} [Group U] [Fintype U]
    (ψ : U →* ℂ) (hψ : ψ ≠ 1) : (∑ x : U, ψ x) = 0 := by
  obtain ⟨t, ht⟩ := exists_ne_one ψ hψ
  have he : (∑ x : U, ψ (t * x)) = ∑ x : U, ψ x :=
    Equiv.sum_comp (Equiv.mulLeft t) ψ
  simp only [map_mul, ← Finset.mul_sum] at he
  have hz : (ψ t - 1) * (∑ x : U, ψ x) = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

private theorem sum_compl_nontrivial {U : Type*} [Group U] [Fintype U] [DecidableEq U]
    (Z : Finset U) (ψ : U →* ℂ) (hψ : ψ ≠ 1) :
    (∑ v ∈ Zᶜ, ψ v) = -(∑ v ∈ Z, ψ v) := by
  have h := Finset.sum_add_sum_compl Z ψ
  rw [sum_nontrivial ψ hψ] at h
  linear_combination h

private theorem norm_character {U : Type*} [Group U] [Fintype U] (ψ : U →* ℂ) (x : U) :
    ‖ψ x‖ = 1 :=
  ((AddChar.toMonoidHomEquiv (A := Additive U) (M := ℂ)).symm ψ).norm_apply (Additive.ofMul x)

variable {P : ℕ} [Fact P.Prime]

/-- The four forbidden unit classes are the two signs of 1 and u. -/
noncomputable def forbidden (u : (ZMod P)ˣ) : Finset (ZMod P)ˣ := {1, -1, u, -u}

omit [Fact P.Prime] in
private theorem one_ne_neg_one (hP : 17 ≤ P) : (1 : (ZMod P)ˣ) ≠ -1 := by
  intro h
  have he : (1 : ZMod P) = -1 := congrArg (fun x : (ZMod P)ˣ => (x : ZMod P)) h
  have hTwo : (2 : ZMod P) = 0 := calc
    _ = (1 : ZMod P) + 1 := by norm_num
    _ = (1 : ZMod P) + -1 := congrArg (fun y : ZMod P => (1 : ZMod P) + y) he
    _ = 0 := by simp
  have hDvd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp (by simpa using hTwo)
  have hLe := Nat.le_of_dvd (by decide : 0 < 2) hDvd
  omega

omit [Fact P.Prime] in
private theorem neg_one_mul_unit (v : (ZMod P)ˣ) : (-1 : (ZMod P)ˣ) * v = -v := by
  apply Units.ext
  simp

private theorem card_units_lower (hP : 17 ≤ P) : 16 ≤ Fintype.card (ZMod P)ˣ := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : P.Prime)]
  omega

private theorem choose_negative (hP : 17 ≤ P) (χ : (ZMod P)ˣ →* ℂ) (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) : ∃ u : (ZMod P)ˣ, χ u = -1 ∧ u ≠ 1 ∧ u ≠ -1 := by
  have hChoice (x : (ZMod P)ˣ) : χ x = 1 ∨ χ x = -1 := by
    have hSquare : (χ x) ^ 2 = 1 := congrArg (fun ψ : (ZMod P)ˣ →* ℂ => ψ x) hχ2
    have hZero : (χ x - 1) * (χ x + 1) = 0 := by linear_combination hSquare
    exact (mul_eq_zero.mp hZero).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  obtain ⟨x, hx⟩ := exists_ne_one χ hχ
  have hxNeg := (hChoice x).resolve_left hx
  by_cases hxOne : x = -1
  · let A : Finset (ZMod P)ˣ := {1, -1}
    have hCard : A.card = 2 := by
      unfold A
      rw [Finset.card_insert_of_notMem (by simpa using one_ne_neg_one hP), Finset.card_singleton]
    have hSize : 0 < Aᶜ.card := by
      rw [Finset.card_compl, hCard]
      have hN := card_units_lower hP
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hSize
    have hv' : v ≠ 1 ∧ v ≠ -1 := by simpa [A] using hv
    rcases hChoice v with hvPos | hvNeg
    · refine ⟨-v, ?_, ?_, ?_⟩
      · rw [← neg_one_mul_unit v, map_mul, hvPos, mul_one, ← hxOne, hxNeg]
      · intro he
        exact hv'.2 (by simpa using congrArg Neg.neg he)
      · intro he
        exact hv'.1 (by simpa using congrArg Neg.neg he)
    · exact ⟨v, hvNeg, hv'.1, hv'.2⟩
  · exact ⟨x, hxNeg, fun he => hx (by simp [he]), hxOne⟩

/-- Four classes cancel a nontrivial quadratic character and leave at
least three quarters of the units, with bounded other coefficients. -/
theorem exists_balanced (hP : 17 ≤ P) (χ : (ZMod P)ˣ →* ℂ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    ∃ u : (ZMod P)ˣ, χ u = -1 ∧ u ≠ 1 ∧ u ≠ -1 ∧
      (forbidden u).card = 4 ∧
      (∑ v ∈ forbidden u, χ v) = 0 ∧ (∑ v ∈ (forbidden u)ᶜ, χ v) = 0 ∧
      (∀ ψ : (ZMod P)ˣ →* ℂ, ψ ≠ 1 → ‖∑ v ∈ (forbidden u)ᶜ, ψ v‖ ≤ 4) ∧
      (3 / 4 : ℝ) * Fintype.card (ZMod P)ˣ ≤ ((forbidden u)ᶜ.card : ℝ) := by
  obtain ⟨u, hu, hu1, huN⟩ := choose_negative hP χ hχ hχ2
  have h1 := one_ne_neg_one hP
  have hNu1 : -u ≠ 1 := fun h => huN (by simpa using congrArg Neg.neg h)
  have hNuN : -u ≠ -1 := fun h => hu1 (by simpa using congrArg Neg.neg h)
  have huNu : u ≠ -u := by
    intro he
    exact h1 (mul_right_cancel (by rw [one_mul, neg_one_mul_unit]; exact he))
  have hi1 : (1 : (ZMod P)ˣ) ∉ ({-1, u, -u} : Finset (ZMod P)ˣ) := by
    simp [h1, hu1.symm, hNu1.symm]
  have hi2 : (-1 : (ZMod P)ˣ) ∉ ({u, -u} : Finset (ZMod P)ˣ) := by
    simp [huN.symm, hNuN.symm]
  have hi3 : u ∉ ({-u} : Finset (ZMod P)ˣ) := by simp [huNu]
  have hCard : (forbidden u).card = 4 := by
    unfold forbidden
    rw [Finset.card_insert_of_notMem hi1, Finset.card_insert_of_notMem hi2,
      Finset.card_insert_of_notMem hi3, Finset.card_singleton]
  have hSum : (∑ v ∈ forbidden u, χ v) = 0 := by
    unfold forbidden
    rw [Finset.sum_insert hi1, Finset.sum_insert hi2, Finset.sum_insert hi3, Finset.sum_singleton,
      ← neg_one_mul_unit u, map_mul, hu, map_one]
    ring
  refine ⟨u, hu, hu1, huN, hCard, hSum, ?_, ?_, ?_⟩
  · rw [sum_compl_nontrivial (forbidden u) χ hχ, hSum, neg_zero]
  · intro ψ hψ
    rw [sum_compl_nontrivial (forbidden u) ψ hψ, norm_neg]
    calc
      _ ≤ ∑ v ∈ forbidden u, ‖ψ v‖ := norm_sum_le _ _
      _ = _ := by simp [norm_character, hCard]
  · have hN := card_units_lower hP
    have hAdd : (forbidden u)ᶜ.card + 4 = Fintype.card (ZMod P)ˣ := by
      rw [Finset.card_compl, hCard]
      omega
    have hAddR : ((forbidden u)ᶜ.card : ℝ) + 4 = Fintype.card (ZMod P)ˣ := by
      exact_mod_cast hAdd
    have hNR : (16 : ℝ) ≤ Fintype.card (ZMod P)ˣ := by exact_mod_cast hN
    linarith only [hAddR, hNR]

end BPSW.SieveBalance

#check @BPSW.SieveBalance.exists_balanced
#print axioms BPSW.SieveBalance.exists_balanced
