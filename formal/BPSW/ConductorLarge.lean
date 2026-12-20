import BPSW.ConductorMoment
import BPSW.PrimitivePair

set_option Elab.async false
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.ConductorLarge

variable {ι : Type*} [Fintype ι]

/-- Every conductor is counted once, even when it admits several characters
meeting the threshold. No coprimality assumption is needed on the samples. -/
theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset ℕ) {F : ℝ} (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 2 * F)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      H ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ j * j.factorial *
      (↑(x ^ j + 1 : ℕ) + S.card * (4 * F ^ 2)) := by
  choose χ hprim hχ using fun a : S => hlarge a.val a.property
  let f (a : S) : ℕ →* ℂ :=
    { toFun := fun n => χ a (n : ZMod a.val)
      map_one' := by simp
      map_mul' := by intros; rw [Nat.cast_mul, map_mul] }
  have nz (a : S) : NeZero a.val := ⟨(hS _ a.property).1.ne'⟩
  have hn (a : S) (_ : a ∈ Finset.univ) (n : ℕ) : ‖f a n‖ ≤ 1 := by
    letI := nz a
    exact (χ a).norm_le_one _
  have pairs (a : S) (_ : a ∈ Finset.univ) (d : S) (_ : d ∈ Finset.univ) (had : a ≠ d) :
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ 4 * F ^ 2 := by
    letI := nz a
    letI := nz d
    refine (PrimitivePair.partial_le (χ a) (χ d) (hprim a) (hprim d)
      (fun he => had (Subtype.ext he)) _).trans ?_
    rw [Nat.cast_mul]
    have ha := (hS a a.property).2
    have hd := (hS d d.property).2
    exact (mul_le_mul ha hd (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)).trans
      (by apply le_of_eq; ring)
  simpa only [Finset.card_univ, Fintype.card_coe] using
    ConductorMoment.count_le b hinj hp hx Finset.univ f t ht j hH
      (by positivity : 0 ≤ 4 * F ^ 2) (fun a _ => hχ a) hn pairs

private theorem absorb {n A D X B : ℝ} (hn : 0 ≤ n)
    (h : n ≤ A * (X + n * D)) (hd : 2 * A * D ≤ 1) (hx : 2 * A * X ≤ B) :
    n ≤ B := by
  have hh := mul_le_mul_of_nonneg_left hd hn
  linarith

/-- Two scalar checks suffice for the dyadic bound. The threshold is for
the mean and the right hand side B can be any real number. -/
theorem dyadic [Nonempty ι] (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset ℕ) {F : ℝ} (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 2 * F)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) (j : ℕ) {J B : ℝ} (hJ : 0 < J)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖)
    (hD : 2 * (J ^ (4 * j) * j.factorial / (Fintype.card ι : ℝ) ^ j) * (4 * F ^ 2) ≤ 1)
    (hX : 2 * (J ^ (4 * j) * j.factorial / (Fintype.card ι : ℝ) ^ j) *
      ↑(x ^ j + 1 : ℕ) ≤ B) :
    (S.card : ℝ) ≤ B := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := count_le b hinj hp hx S hS t ht j
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) / J ^ 2) hlarge
  refine absorb (Nat.cast_nonneg _) ?_ hD hX
  have he : J ^ (4 * j) = ((J ^ 2) ^ j) ^ 2 := by
    rw [← pow_mul, ← pow_mul, show 2 * (j * 2) = 4 * j by omega]
  rw [he]
  rw [div_pow, div_pow] at h
  field_simp at h ⊢
  linarith

end BPSW.ConductorLarge

#check @BPSW.ConductorLarge.count_le
#check @BPSW.ConductorLarge.dyadic
#print axioms BPSW.ConductorLarge.count_le
#print axioms BPSW.ConductorLarge.dyadic
