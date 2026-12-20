import BPSW.SieveMoment
import BPSW.SieveInput
import BPSW.PrimitivePair

set_option Elab.async false
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.SieveHigh

variable {ι : Type*} [Fintype ι]

/-- Every conductor is counted once, even when it admits several characters
meeting the threshold. No coprimality assumption is needed on the samples. -/
theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset ℕ) {Q : ℕ} (hS : ∀ m ∈ S, 0 < m ∧ m ≤ Q)
    (t : ι → ℂ) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      H ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤ (∑ i, ‖t i‖ ^ 2) ^ j * j.factorial *
      (↑(x ^ j + 1 : ℕ) + S.card * ((Q:ℝ) ^ 2)) := by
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
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ (Q:ℝ) ^ 2 := by
    letI := nz a
    letI := nz d
    refine (PrimitivePair.partial_le (χ a) (χ d) (hprim a) (hprim d)
      (fun he => had (Subtype.ext he)) _).trans ?_
    rw [← Nat.cast_pow,pow_two]
    exact Nat.cast_le.mpr (Nat.mul_le_mul (hS a a.property).2 (hS d d.property).2)
  simpa only [Finset.card_univ, Fintype.card_coe] using
    SieveMoment.count_le b hinj hp hx Finset.univ f t j hH
      (by positivity : 0 ≤ (Q:ℝ) ^ 2) (fun a _ => hχ a) hn pairs


theorem band {T S : Finset ℕ} {x Q : ℕ} {w : ℕ → ℝ} {e : ℝ}
    (hp : MasterCrt.Primes T) (hx : ∀ a ∈ T, a ≤ x) (hX : 0 < x)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ Q) (he : 0 < e)
    (hl : ∀ n ∈ S, ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
      e < ‖SievePrimitive.sum T w ⟨n,χ⟩‖)
    (j : ℕ) (hj : Q^3 ≤ x^j) :
    (S.card:ℝ) ≤ (∑ a ∈ T, (w a)^2)^j * j.factorial * (3*(x:ℝ)^j) / (e^j)^2 := by
  let t (a : T) : ℂ := w a
  have hh (n) (hn : n ∈ S) : ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
      e ≤ ‖∑ i : T, t i * χ (i.val : ZMod n)‖ := by
    obtain ⟨χ,hχ,h⟩ := hl n hn
    refine ⟨χ,hχ,?_⟩
    have heq : (∑ i : T, t i * χ (i.val : ZMod n)) = SievePrimitive.sum T w ⟨n,χ⟩ :=
      Finset.sum_attach T (fun a => (w a:ℂ) * χ (a : ZMod n))
    rw [heq]
    exact h.le
  have ht : (∑ i : T, ‖t i‖ ^ 2) = ∑ a ∈ T, (w a)^2 := by
    simp only [t,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Finset.sum_attach T (fun a => (w a)^2)
  have h := count_le (fun a : T => a.val) Subtype.val_injective
    (fun a => hp _ a.property) (fun a => hx _ a.property) S hs t j he.le hh
  rw [ht] at h
  have hc : S.card ≤ Q := by
    have hu : S ⊆ Finset.Icc 1 Q := fun n hn => Finset.mem_Icc.mpr (hs n hn)
    simpa [Nat.card_Icc] using Finset.card_le_card hu
  have hv : x^j + 1 + S.card * Q^2 ≤ 3 * x^j := by
    have hh' : S.card * Q^2 ≤ x^j :=
      (Nat.mul_le_mul_right _ hc).trans (by rw [← pow_succ']; exact hj)
    have := pow_pos hX j
    omega
  apply (le_div_iff₀ (by positivity)).mpr
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by positivity))

end BPSW.SieveHigh

#check @BPSW.SieveHigh.count_le
#check @BPSW.SieveHigh.band
#print axioms BPSW.SieveHigh.count_le
#print axioms BPSW.SieveHigh.band
