import BPSW.MasterFresh
import BPSW.MasterPacking

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterShortage

open MasterEnergy MasterFresh MasterSupport MasterPacking MasterThinning
variable {γ ι H Ω : Type*} [CommGroup H] {F : γ → Type*} [∀ t, CommGroup (F t)]
variable {α β G : Type*} [CommGroup G] [Fintype G] [Fintype ι]

/-- At a modulus with too few large characters some successful trial
admits a permitted deletion after which too few tags have records.
Every record must factor through the actual common and tagged groups. -/
theorem exists_shortage [Fintype H] [∀ t, Fintype (F t)]
    (b : ι → G) (high full : α → Finset β) (tag : α → γ) (valid : α → Prop)
    (χ : α → AddChar (Additive G) ℂ) (c : α → ℂ)
    (u : ι → H →* ℂ) (v : ι → ∀ t, F t →* ℂ) (a : α → H) (q : ∀ i, F (tag i))
    {K : β → Type*} [∀ p, CommGroup (K p)] (π : ∀ p, AddChar (Additive G) ℂ →* K p)
    {B D m r s d R : ℕ} {E : ℝ} (hR : 0 < R) (hF : ∀ t, Fintype.card (F t) ≤ R)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hord : ∀ i, valid i → ∀ p ∈ high i, d ≤ orderOf (π p (χ i)))
    (hzero : ∀ i, valid i → ∀ p ∉ full i, π p (χ i) = 1)
    (hc : ∀ i, valid i → ‖c i‖ = 1)
    (huv : ∀ i, valid i → ∀ j, ‖u j (a i) * v j (tag i) (q i)‖ = 1)
    (herr : ∀ i, valid i →
      (∑ j, ‖c i * χ i (Additive.ofMul (b j)) * (u j (a i) * v j (tag i) (q i)) - 1‖) ≤ E)
    (hsmall : 4 * (d : ℝ) * (((r*s : ℕ) : ℝ) * E) ≤ Fintype.card ι)
    (M : Finset β) (Ω₀ : Finset Ω) (T : Finset γ)
    (selected : Ω → Finset β) (p : β → ℝ) (w : Ω → ℝ)
    {l N k : ℕ} {ρ q₀ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q₀)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (h : DominatedThinning M Ω₀ selected p w)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ Ω₀, w ω) - ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q₀)
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N)
    (hscarce : (Fintype.card H * R ^ s) *
      (Finset.univ.filter fun ψ : AddChar (Additive G) ℂ =>
        (Fintype.card ι : ℝ) ≤ 2 * ‖characterSum b ψ‖).card < d ^ (r * s)) :
    ∃ ω ∈ Ω₀, ∃ X : Finset β, X.card < r*s ∧ (X ∩ selected ω).card ≤ k ∧
      ((T.filter fun t => ∃ a : α, Eligible high full tag valid X D l t a ∧
        high a ⊆ selected ω).card : ℝ) < q₀ := by
  by_contra! hno
  apply not_le_of_gt hscarce
  refine count_of_available b high full tag valid χ c u v a q π hR hF hB hD hbin
    ?_ hord hzero hc huv herr hsmall
  refine availability_for_all high full tag valid M Ω₀ T selected p w hρ hρ1 hq
    hp h ?_ hLower hNeed
  intro ω hω X hx hk
  let U := T.filter fun t => ∃ a : α, Eligible high full tag valid X D l t a ∧
    high a ⊆ selected ω
  exact ⟨U, Finset.filter_subset _ _, hno ω hω X hx hk,
    fun _ ht => (Finset.mem_filter.mp ht).2⟩

end BPSW.MasterShortage

#check @BPSW.MasterShortage.exists_shortage
#print axioms BPSW.MasterShortage.exists_shortage
