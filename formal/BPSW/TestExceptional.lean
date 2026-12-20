import BPSW.TestSpectrum
import BPSW.TestPower

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.JointBernoulli Real

namespace BPSW.TestExceptional

variable {ι β δ κ : Type*} [Fintype ι] {M : Finset β} {x : ℕ}

noncomputable def readWord (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : ι → ℂ) (z : Word) (i : ι) :=
  t i * ∏ p ∈ l.S, z p (Additive.ofMul (u p i))

/-- The exception depends only on the unforced pair. No information
about a tuple or a chosen witness is conditioned on. -/
def exceptional (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (q : ℕ) (F G : ℝ) (a c : Finset β) : Prop :=
  ∃ (d : δ) (z : Word) (j : ℕ), 0 < j ∧ j < q ∧
    (∀ p ∈ active l.S z j, l.tag p ∈ a ∪ c) ∧
    F ≤ (modulus (active l.S z j) : ℝ) ∧ (modulus (active l.S z j) : ℝ) ≤ G ∧
    (Fintype.card ι : ℝ) / (q : ℝ) ^ 2 ≤ ‖∑ i, readWord l u (t d) z i ^ j‖

theorem small (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) {q : ℕ} {F G : ℝ} {a c : Finset β}
    (h : ¬ exceptional l u t q F G a c) (d : δ) (z : Word) (j : ℕ)
    (hj : 0 < j) (hjq : j < q)
    (ha : ∀ p ∈ active l.S z j, l.tag p ∈ a ∪ c)
    (hf : F ≤ (modulus (active l.S z j) : ℝ))
    (hg : (modulus (active l.S z j) : ℝ) ≤ G) :
    ‖∑ i, readWord l u (t d) z i ^ j‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2 :=
  le_of_not_ge (fun hh => h ⟨d,z,j,hj,hjq,ha,hf,hg,hh⟩)

variable [Nonempty ι] [Fintype δ] [Fintype κ]

/-- A bound for the union over all powers, twists and conductors, charging
each primitive conductor only once per window and twist. -/
theorem rare (l : Labels M) (p : β → ℝ) (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    (hx : ∀ i, b i ≤ x) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (u : ∀ p : ℕ, ι → (ZMod p)ˣ) (hu : ∀ p ∈ l.S, ∀ i, (u p i : ZMod p) = b i)
    (t : δ → ι → ℂ) (ht : ∀ d i, ‖t d i‖ = 1)
    {q : ℕ} (hq : 0 < q) (hmax : 1000 * log q ≤ log x)
    {F G : ℝ} (hF : 0 < F) (v : κ → Window x) (hv : ∀ k, F ≤ (v k).F)
    (hcover : ∀ m : ℝ, F ≤ m → m ≤ G → ∃ k, (v k).F ≤ m ∧ m ≤ 2 * (v k).F) :
    (∑ a ∈ M.powerset, ∑ c ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p c * (if exceptional l u t q F G a c then (1 : ℝ) else 0)) ≤
      (Fintype.card δ : ℝ) * (q * (Fintype.card κ : ℝ)) * F ^ (-68 / 100 : ℝ) := by
  let D := (Finset.univ : Finset (δ × Fin q × κ))
  let bands (d : δ × Fin q × κ) :=
    band l b (q : ℝ) (v d.2.2) (fun i => t d.1 i ^ d.2.1.val)
      (fun i => by simp [norm_pow,ht])
  have cv (a) (_ : a ∈ M.powerset) (c) (_ : c ∈ M.powerset)
      (h : exceptional l u t q F G a c) :
      ∃ d ∈ D, ∃ m ∈ (bands d).S, support l m ⊆ a ∪ c := by
    obtain ⟨d,z,j,_,hj,ha,hf,hg,hh⟩ := h
    obtain ⟨k,hk⟩ := hcover _ hf hg
    refine ⟨(d, ⟨j,hj⟩, k), Finset.mem_univ _, modulus (active l.S z j),
      covered l b q (v k) (t d) z j u hu hk hh, ?_⟩
    rw [support_eq l (active l.S z j) (Finset.filter_subset _ _)]
    exact Finset.image_subset_iff.mpr ha
  have prob := TestBands.rare M p hp l.r hsmall b hinj hprime hx (support l)
    (by exact_mod_cast hq : (0 : ℝ) < q) hpop hmax D bands hF (fun d _ => hv d.2.2)
    (exceptional l u t q F G) cv
  simpa only [D, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using prob

end BPSW.TestExceptional

#check @BPSW.TestExceptional.small
#check @BPSW.TestExceptional.rare
#print axioms BPSW.TestExceptional.small
#print axioms BPSW.TestExceptional.rare
