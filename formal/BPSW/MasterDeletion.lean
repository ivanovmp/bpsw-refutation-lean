import BPSW.MasterTag

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
namespace BPSW.MasterDeletion

open MasterTag MasterRecord NegFifteenSupport NegFifteenProduct NegFifteenFullNeighbours
open MasterEnergy MasterThinning

variable {W d P : ℕ} {R : ℕ → ℕ} [NeZero d] [∀ a, NeZero (R a)]

/-- Data for a single deletion. Both the retained labels and the
arithmetic target may vary with the outcome and the deleted set. -/
structure Sample (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (T X sel : Finset ℕ) (D l t : ℕ) (e q₀ : ℝ)
    {ι : Type} [Fintype ι] (Q : ℕ) [NeZero Q] (j : ι → ℕ) [∀ i, NeZero (j i)] where
  ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ
  y : ℕ → (ZMod Q)ˣ
  I : Finset ι
  place : Placement F b v α j ρ y X sel D I
  B : Finset ℕ
  sub : F ⊆ B
  target : ℕ
  hu : ∀ i ∈ B, (u i : ZMod d) = i
  hy : ∀ i ∈ B, (y i : ZMod Q) = i
  primes : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i
  old : ∀ i ∈ B, OldConditions i target d Q
  hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : target ^ 2 ≡ 1 [MOD d]
  p : ℝ
  hp : 0 ≤ p
  hp1 : p ≤ 1
  L : ℕ
  q : ℝ
  eq : q = 1 - (1-p)^L
  hq : 0 < q
  hq1 : q < 1
  E : ℕ
  M : ℕ
  hm : ∀ i : ℕ, 0 < i → i ≤ M → i ∣ E
  hL : E ∣ L
  paid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ L
  label : 2 ^ (Monoid.exponent (ZMod Q)ˣ).factorization 2 ∣ L
  ε : ℝ
  δ : ℝ
  hε : 0 ≤ ε
  hδ : ε ≤ δ
  N : ℕ
  bound : ℕ
  H : ℕ
  n : ℕ
  z : ℕ
  hN : (∏ i, Nat.card (AddChar (Additive (ZMod (j i))ˣ) ℂ)) ≤ 2 ^ N
  scale : (N : ℝ)^2 * ((E : ℝ)^2 * ε) ≤ δ
  hn : n ≤ T.card
  quota : q₀ ≤ n
  gap : ∀ (ψ : Ch d) (ν : Ch Q),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i))‖ ^ 2)
      ≤ δ → mass ρ ν ≤ bound ∨ H < mass ρ ν
  test : ¬ pureLarge ρ B u y δ H →
    ∃ Z : Finset ℕ, Z.card ≤ z ∧ ∀ a ∈ T, a ∉ Z →
      ∀ (ψ : Ch d) (ν : Ch Q) (χ : Ch (R a)),
      (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i)) *
        χ (Additive.ofMul (r a i))‖ ^ 2) < ε → M < orderOf χ → H < mass ρ ν
  sieve : primeLists ρ B T u y R r target E L bound (n+z) p q ε
  x : ℕ
  he : 0 ≤ e
  scaleF : (F.card : ℝ) * δ ≤ e^2
  hx : 0 < x
  htpos : 0 < t
  hcard : ∀ i, Nat.card (ZMod (j i))ˣ ≤ x
  hH : t ^ Fintype.card ι * x ^ (l + I.card - 1) ≤ H

def ready (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (T X sel : Finset ℕ) (D l t : ℕ) (e q₀ : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Q : ℕ) (_ : NeZero Q)
    (j : ι → ℕ) (_ : ∀ i, NeZero (j i)) (_ : ∀ i, IsCyclic (ZMod (j i))ˣ),
    Nonempty (Sample F b u v r α T X sel D l t e q₀ Q j)

/-- At the deletion where the master's tag count falls short, the
two tests and prime lists force the original arithmetic product. -/
theorem product_of_shortage (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (T X sel : Finset ℕ) (D l t : ℕ) (e q₀ : ℝ)
    (hready : ready F b u v r α T X sel D l t e q₀)
    (hshort : ((T.filter (tags F b u v r α t e X D l sel)).card : ℝ) < q₀) :
    ∃ a ∈ T, ∃ A : Finset ℕ, ∃ target Q : ℕ, ProductWitness A {a} target d Q := by
  obtain ⟨ι, _, Q, _, j, _, _, ⟨s⟩⟩ := hready
  rcases witness_or_support s.ρ s.B T s.target u s.y R r s.hu s.hy s.primes s.old
    s.hd s.ht s.ht2 s.p s.hp s.hp1 s.L s.eq s.hq s.hq1 s.E s.M s.hm s.hL s.paid
    s.label s.ε s.δ s.hε s.hδ s.N s.bound s.H s.n s.z s.hN s.scale s.hn
    s.gap s.test s.sieve with ⟨a, ha, A, _, hw⟩ | ⟨U, hU, hsize, hall⟩
  · exact ⟨a, ha, A, s.target, Q, hw⟩
  · exfalso
    apply hshort.not_ge
    have hh : U ⊆ T.filter (tags F b u v r α t e X D l sel) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨hU ha,
        tag_of_support F b u v r α j s.ρ s.y X sel D s.I s.place s.B s.sub
          s.he s.scaleF s.hx s.htpos s.hcard s.hH (hall a ha)⟩
    exact s.quota.trans (by exact_mod_cast hsize.trans (Finset.card_le_card hh))

variable {Ω : Type*} [NeZero W]

/-- At a sparse modulus, uniform sampling data suffice for a product
and hence contradict the original SS statement. -/
theorem product_of_sparse (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    {B D m h s t A : ℕ} {e : ℝ} (hR : 0 < A) (hF : ∀ a, Fintype.card (Ch (R a)) ≤ A)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F)
    (M : Finset ℕ) (Ω₀ : Finset Ω) (T : Finset ℕ)
    (selected : Ω → Finset ℕ) (p : ℕ → ℝ) (w : Ω → ℝ)
    {l N k : ℕ} {ρ q₀ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q₀)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (hw : DominatedThinning M Ω₀ selected p w)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ Ω₀, w ω) - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q₀)
    (hNeed : B ^ h * m ≤ (B - D) ^ h * N)
    (hscarce : (Fintype.card (Ch d × Ch P) * A ^ s) *
      (Finset.univ.filter fun ψ : Ch W =>
        (Fintype.card ↥F : ℝ) ≤ 2 * ‖characterSum (fun j : ↥F => b j) ψ‖).card < t ^ (h * s))
    (huniform : ∀ ω ∈ Ω₀, ∀ X : Finset ℕ, X.card < h*s → (X ∩ selected ω).card ≤ k →
      ready F b u v r α T X (selected ω) D l t e q₀) :
    ∃ a ∈ T, ∃ A : Finset ℕ, ∃ target Q : ℕ, ProductWitness A {a} target d Q := by
  obtain ⟨ω, hω, X, hx, hk, hs⟩ := scarce_records F b u v r α hR hF hB hD hbin hsmall
    M Ω₀ T selected p w hρ hρ1 hq hp hw hLower hNeed hscarce
  exact product_of_shortage F b u v r α T X (selected ω) D l t e q₀
    (huniform ω hω X hx hk) hs

end BPSW.MasterDeletion
#check @BPSW.MasterDeletion.product_of_shortage
#print axioms BPSW.MasterDeletion.product_of_shortage
#check @BPSW.MasterDeletion.product_of_sparse
#print axioms BPSW.MasterDeletion.product_of_sparse
