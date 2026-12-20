import BPSW.TestUpper
import BPSW.TestOverlap

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking
open BPSW.TestConcentration BPSW.TestForcing BPSW.TestCoupling

namespace BPSW.TestPower

variable {ι β γ : Type*} [Fintype ι] [Nonempty ι]
variable {M : Finset β} {p : β → ℝ} {labels : ι → Finset β}
    {E : Finset (Finset β)} {A : Finset β → Finset ι} {ρ R : ℝ} {s : ℕ}

/-- An exceptional set controlled before forcing, plus a bounded family
of quotient words for each remaining pair, bound the original event. -/
theorem rare (H : Packed M p labels E A (s + 1) ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (r : (Fin (s + 1) → ι) → Finset β → γ) (V : (Fin (s + 1) → ι) → Finset γ)
    (hv : ∀ u, ∀ a ∈ completions M labels E A u, r u a ∈ V u)
    {K : ℝ} (hk : 0 ≤ K) (hK : ∀ u, ((V u).card : ℝ) ≤ K)
    (bad : Finset β → Finset β → Prop) {B L : ℝ} (hL : 0 ≤ L)
    (hbad : (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if bad a b then 1 else 0)) ≤ B)
    {q : ℕ} (hq : 0 < q)
    (hgood : ∀ a ∈ M.powerset, ∀ b ∈ M.powerset, ¬ bad a b →
      ∃ W : Finset (ι → ℂ), (W.card : ℝ) ≤ L ∧
        (∀ z ∈ W, ∀ i, ‖z i‖ = 1) ∧
        (∀ z ∈ W, ∀ l : ℕ, 0 < l → l < q →
          ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2) ∧
        ∀ u ∈ matched M labels E A r a b, ∃ z ∈ W, ∃ w : ℂ,
          ∀ j, (q : ℝ) * ‖z (u j) - w‖ ≤ 1 / 20) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 ≤
      8 ^ (2 * (s + 1)) * K * (L * (4 / (q : ℝ)) ^ s + B) := by
  let Z (a b : Finset β) := ((matched M labels E A r a b).card : ℝ)
  let N := (Fintype.card ι : ℝ) ^ (s + 1)
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hn' : 0 < N := pow_pos hn _
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have trivial (a b) : Z a b ≤ N := by
    have hh := Finset.card_le_univ (matched M labels E A r a b)
    rw [Fintype.card_fun, Fintype.card_fin] at hh
    unfold Z N
    exact_mod_cast hh
  have cell (a) (ha : a ∈ M.powerset) (b) (hb : b ∈ M.powerset) (h : ¬ bad a b) :
      Z a b ≤ L * (4 / (q : ℝ)) ^ s * N := by
    obtain ⟨W,hw,hz,hs,hc⟩ := hgood a ha b hb h
    have hl := TestUpper.cover (matched M labels E A r a b) W (fun z => z) hq hz hs hc
    apply le_of_mul_le_mul_right _ (pow_pos hq' s)
    refine hl.trans ?_
    calc
      _ ≤ L * 4 ^ s * N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hw (by positivity)) hn'.le
      _ = _ := by
        rw [div_pow]
        field_simp
  have avg := TestUpper.average H.prob bad Z
    (by positivity : 0 ≤ L * (4 / (q : ℝ)) ^ s * N) (fun a _ b _ => trivial a b) cell
  apply le_of_mul_le_mul_right _ hn'
  refine (two H hR hρ hrate r V hv hK).trans ?_
  rw [mul_assoc (8 ^ (2 * (s + 1)) * K)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine avg.trans ?_
  rw [add_mul, mul_comm B]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad hn'.le)

end BPSW.TestPower

#check @BPSW.TestPower.rare
#print axioms BPSW.TestPower.rare
