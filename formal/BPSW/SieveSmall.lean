import BPSW.SieveBands

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveSpectral BPSW.SieveAverage BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.SieveSmall

variable {T : Finset ℕ} {w : ℕ → ℝ} {D F R : ℕ} {except : Packet → Prop}

theorem count (R D : ℕ) (except : Packet → Prop) :
    (packets D R except).card ≤ R^2 := by
  let A := Finset.Ioc 1 R
  let f (n : ℕ) := (Finset.univ : Finset (DirichletCharacter ℂ n))
  have hh (n) (hn : n ∈ A) : (f n).card ≤ R := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    letI : NeZero n := ⟨by omega⟩
    let g (χ : DirichletCharacter ℂ n) : AddChar (Additive (ZMod n)ˣ) ℂ := {
      toFun := fun x => χ x.toMul
      map_zero_eq_one' := by change χ (↑(1 : (ZMod n)ˣ)) = 1; simp
      map_add_eq_mul' := fun x y => by
        change χ (↑(x.toMul * y.toMul)) = _
        rw [Units.val_mul,map_mul]
    }
    have hi : Function.Injective g := by
      intro χ ψ h
      rw [MulChar.ext_iff]
      exact fun x => DFunLike.congr_fun h (Additive.ofMul x)
    refine le_trans (Fintype.card_le_of_injective g hi) ?_
    rw [AddChar.card_eq, Fintype.card_congr (Additive.ofMul : (ZMod n)ˣ ≃ Additive (ZMod n)ˣ).symm,
      ZMod.card_units_eq_totient]
    exact (Nat.totient_le _).trans hu
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_sigma, pow_two]
  exact (Finset.sum_le_sum hh).trans (by
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simp [A,Nat.card_Ioc]))

noncomputable def cap (D R : ℕ) (b c a : ℝ) :=
  (R:ℝ)^2 * ((D:ℝ)^(1/8:ℝ) * (a * b)) +
    ((D:ℝ)/R)^(1/8:ℝ) * a * c

theorem bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < R)
    (hsmall : ∀ i ∈ packets D R except, value T w i ≤ b)
    (hmean : (∑ i ∈ packets D F except, value T w i) ≤ c) :
    budget D (packets D F except) Sigma.fst (fun i => a * value T w i) ≤ cap D R b c a := by
  let L := (D:ℝ)^(1/8:ℝ) * (a*b)
  let H := ((D:ℝ)/R)^(1/8:ℝ) * a
  let I := packets D F except
  have hh (i : Packet) (hi : i ∈ I) :
      ((D:ℝ)/i.1)^(1/8:ℝ) * (a * value T w i) ≤
        (if i.1 ≤ R then L else 0) + H * value T w i := by
    have hv : 0 ≤ value T w i := norm_nonneg _
    obtain ⟨⟨hl,_⟩,hu⟩ := mem.mp hi
    have hp : (1:ℝ) ≤ i.1 := by exact_mod_cast hl.le
    split
    · next h =>
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by unfold H; positivity) hv)
      exact mul_le_mul (Real.rpow_le_rpow (by positivity)
        (div_le_self (Nat.cast_nonneg _) hp) (by norm_num))
        (mul_le_mul_of_nonneg_left (hsmall i (mem.mpr ⟨⟨hl,h⟩,hu⟩)) ha)
        (mul_nonneg ha hv) (by positivity)
    · next h =>
      rw [zero_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hr)
            (Nat.cast_le.mpr (le_of_not_ge h))) (by norm_num)) ha) hv
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have hs : I.filter (fun i => i.1 ≤ R) ⊆ packets D R except := by
    intro i hi
    obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hi
    exact mem.mpr ⟨⟨(mem.mp hx).1.1,hy⟩,(mem.mp hx).2⟩
  have hc := (Finset.card_le_card hs).trans (count R D except)
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (show 0 ≤ L by unfold L; positivity)) (mul_le_mul_of_nonneg_left hmean
    (show 0 ≤ H by unfold H; positivity))

end BPSW.SieveSmall

#check @BPSW.SieveSmall.count
#check @BPSW.SieveSmall.bound
#print axioms BPSW.SieveSmall.count
#print axioms BPSW.SieveSmall.bound
