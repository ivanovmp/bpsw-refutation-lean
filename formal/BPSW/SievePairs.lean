import BPSW.SieveSmall
import BPSW.PrimitivePair

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators ComplexConjugate Classical
open BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.SievePairs

private theorem inv_eq_conj {m : ℕ} (f : DirichletCharacter ℂ m) (x : ZMod m) :
    f⁻¹ x = conj (f x) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · apply Complex.inv_eq_conj
    rw [← hx.unit_spec]
    exact f.unit_norm_eq_one hx.unit
  · rw [f.map_nonunit hx, inv_zero, map_zero]

private theorem sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (w : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, w (i : ZMod M)) = ∑ z : ZMod M, w z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e (fun i => w (i.val : ZMod M)) w (fun _ => rfl)

private theorem partial_of_nontrivial {m : ℕ} [NeZero m]
    (f : DirichletCharacter ℂ m) (hf : f ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, f (n : ZMod m)‖ ≤ (m : ℝ) := by
  refine PeriodRemainder.partial_le (fun n => f (n : ZMod m)) m (NeZero.pos m) ?_ ?_
    (fun n => f.norm_le_one _) N
  · intro n
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · rw [sum_range_eq_sum_zmod f]
    exact MulChar.sum_eq_zero_of_ne_one hf

theorem pair {D F : ℕ} {except : Packet → Prop} {i j : Packet}
    (hi : i ∈ packets D F except) (hj : j ∈ packets D F except)
    (hne : i ≠ j) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, i.2 (n : ZMod i.1) * conj (j.2 (n : ZMod j.1))‖ ≤ (F : ℝ)^2 := by
  rcases i with ⟨m, f⟩
  rcases j with ⟨n, g⟩
  obtain ⟨⟨hm, hmF⟩, _, hf, _⟩ := SieveBands.mem.mp hi
  obtain ⟨⟨hn, hnF⟩, _, hg, _⟩ := SieveBands.mem.mp hj
  change 1 < m at hm
  change 1 < n at hn
  change m ≤ F at hmF
  change n ≤ F at hnF
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  by_cases he : m = n
  · subst n
    have hfg : f ≠ g := fun h => hne (by rw [h])
    have h := partial_of_nontrivial (f * g⁻¹)
      (fun h => hfg (mul_inv_eq_one.mp h)) N
    have hs : (∑ k ∈ Finset.range N, (f * g⁻¹) (k : ZMod m)) =
        ∑ k ∈ Finset.range N, f (k : ZMod m) * conj (g (k : ZMod m)) := by
      exact Finset.sum_congr rfl fun k _ => by rw [MulChar.mul_apply, inv_eq_conj]
    rw [hs] at h
    have hF : (1 : ℝ) ≤ F := by exact_mod_cast (show 1 ≤ F by omega)
    exact h.trans ((Nat.cast_le.mpr hmF).trans (le_self_pow₀ hF (by decide)))
  · refine (PrimitivePair.partial_le f g hf hg he N).trans ?_
    exact_mod_cast (show m * n ≤ F ^ 2 by
      rw [pow_two]
      exact Nat.mul_le_mul hmF hnF)

theorem single {D F : ℕ} {except : Packet → Prop} {i : Packet}
    (hi : i ∈ packets D F except) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, i.2 (n : ZMod i.1)‖ ≤ (F : ℝ) := by
  obtain ⟨⟨hm, hmF⟩, _, hp, _⟩ := SieveBands.mem.mp hi
  letI : NeZero i.1 := ⟨by omega⟩
  have hn : i.2 ≠ 1 := by
    intro he
    have h := DirichletCharacter.eq_one_iff_conductor_eq_one.mp he
    exact hm.ne' (hp.symm.trans h)
  exact (partial_of_nontrivial i.2 hn N).trans (Nat.cast_le.mpr hmF)

end BPSW.SievePairs

#check @BPSW.SievePairs.pair
#check @BPSW.SievePairs.single
#print axioms BPSW.SievePairs.pair
#print axioms BPSW.SievePairs.single
