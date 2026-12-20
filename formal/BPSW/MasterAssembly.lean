import BPSW.MasterDeletion
import BPSW.MasterModulus

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
namespace BPSW.MasterAssembly

open MasterDeletion MasterModulus MasterRecord MasterThinning MasterEnergy NegFifteenProduct

/-- A thinning experiment for an individual modulus. The probability
mass of successful outcomes has not been renormalized. -/
structure Draw (F : Finset ℕ) (W : ℕ) (b : ℕ → (ZMod W)ˣ)
    (t n cost : ℕ) (d : ℕ) [NeZero d] (R : ℕ → ℕ) [∀ a, NeZero (R a)] where
  P : ℕ
  u : ℕ → (ZMod d)ˣ
  v : ℕ → (ZMod P)ˣ
  r : ∀ a, ℕ → (ZMod (R a))ˣ
  α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ
  B : ℕ
  D : ℕ
  m : ℕ
  h : ℕ
  s : ℕ
  A : ℕ
  e : ℝ
  steps : n = h * s
  price : Fintype.card (Ch d × Ch P) * A ^ s ≤ cost
  hR : 0 < A
  hF : ∀ a, Fintype.card (Ch (R a)) ≤ A
  hB : 0 < B
  hD : D ≤ B
  hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m
  hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F
  Ω : Type
  outcomes : Finset Ω
  T : Finset ℕ
  selected : Ω → Finset ℕ
  p : ℕ → ℝ
  w : Ω → ℝ
  l : ℕ
  N : ℕ
  k : ℕ
  ρ : ℝ
  quota : ℝ
  hρ : 0 ≤ ρ
  hρ1 : ρ ≤ 1
  hq : 0 ≤ quota
  hp : ∀ i ∈ W.primeFactors, 0 ≤ p i ∧ p i ≤ ρ
  hw : DominatedThinning W.primeFactors outcomes selected p w
  hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ outcomes, w ω) - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * quota
  hNeed : B ^ h * m ≤ (B - D) ^ h * N
  uniform : ∀ ω ∈ outcomes, ∀ X : Finset ℕ, X.card < h*s → (X ∩ selected ω).card ≤ k →
    ready F b u v r α T X (selected ω) D l t e quota

theorem product_of_draw {F : Finset ℕ} {W : ℕ} [NeZero W] {b : ℕ → (ZMod W)ˣ}
    {t n cost d : ℕ} [NeZero d] {R : ℕ → ℕ} [∀ a, NeZero (R a)]
    (a : Draw F W b t n cost d R)
    (hs : cost * (Finset.univ.filter fun ψ : Ch W =>
      (Fintype.card ↥F : ℝ) ≤ 2 * ‖characterSum (fun j : ↥F => b j) ψ‖).card < t ^ n) :
    ∃ A B : Finset ℕ, ∃ target d Q : ℕ, ProductWitness A B target d Q := by
  rw [a.steps] at hs
  obtain ⟨z, _, A, t₀, Q, h⟩ :=
    product_of_sparse F b a.u a.v a.r a.α a.hR a.hF a.hB a.hD a.hbin a.hsmall
      W.primeFactors a.outcomes a.T a.selected a.p a.w a.hρ a.hρ1 a.hq a.hp a.hw a.hLower
      a.hNeed ((Nat.mul_le_mul_right _ a.price).trans_lt hs) a.uniform
  exact ⟨A, {z}, t₀, d, Q, h⟩

/-- All information still needed from the arithmetic sampling and the
two character estimates. There is no assumption about a hit, a sparse
modulus or a failure of a Boolean primality test. -/
structure Assembly where
  F : Finset ℕ
  nonempty : F.Nonempty
  S : Finset ℕ
  T : Finset ↥S
  p : ℕ → ℝ
  w : ℕ → ℝ
  a : ℕ
  X : ℕ
  z : ℕ
  k : ℕ
  j : ℕ
  L : ℕ
  cost : ℕ
  M : ℕ
  t : ℕ
  n : ℕ
  primes : ∀ i ∈ F, i.Prime
  size : ∀ i ∈ F, i ≤ X
  hX : 0 < X
  hz : 2 ≤ z
  hpow : X ^ j ≤ z ^ L
  hs : ∀ W ∈ S, Squarefree W
  hk : ∀ W ∈ S, W.primeFactors.card ≤ k
  hc : ∀ W : ↥S, ∀ i : ↥F, i.val.Coprime W.val
  ha : 1 ≤ a
  hp : ∀ W ∈ S, ∀ r ∈ W.primeFactors, z ≤ r ∧ r ≤ X ∧
    0 ≤ p r ∧ p r * (r : ℝ) ≤ a
  hw : ∀ W ∈ S, 0 ≤ w W
  hinc : ∀ W ∈ S, w W ≤ ∏ r ∈ W.primeFactors, p r
  total : ∑ W ∈ S, w W ≤ 1
  mass : 1 ≤ (M : ℝ) * (∑ W ∈ T, w W.val)
  diag : X ^ k * j ^ j ≤ (Fintype.card ↥F) ^ j
  gap : M * (cost * (2 ^ (2 * j) * (1 + 2 ^ L * a ^ k))) < t ^ n
  good : ∀ W ∈ T, ∃ (b : ℕ → (ZMod W.val)ˣ) (d : ℕ) (_ : NeZero d)
    (R : ℕ → ℕ) (_ : ∀ a, NeZero (R a)),
    (∀ i : ↥F, b i.val = ZMod.unitOfCoprime i.val (hc W i)) ∧
    Nonempty (Draw F W.val b t n cost d R)

theorem product_of_assembly (m : Assembly) :
    ∃ A B : Finset ℕ, ∃ target d Q : ℕ, ProductWitness A B target d Q := by
  letI : Nonempty ↥m.F := m.nonempty.to_subtype
  letI : ∀ W : ↥m.S, NeZero W.val := fun W => ⟨(m.hs _ W.property).ne_zero⟩
  obtain ⟨W, hW, hshort⟩ := exists_modulus m.S (fun i : ↥m.F => i.val) m.w m.p m.T
    Subtype.val_injective (fun i => m.primes i.val i.property) (fun i => m.size i.val i.property)
    m.hX m.hz m.hpow m.hs m.hk m.hc m.ha m.hp m.hw m.hinc m.total m.mass m.diag m.gap
  obtain ⟨b, d, _, R, _, hb, ⟨a⟩⟩ := m.good W hW
  apply product_of_draw a
  rw [show (fun i : ↥m.F => b i.val) = (fun i : ↥m.F => ZMod.unitOfCoprime i.val (m.hc W i))
    from funext hb]
  exact hshort

theorem not_correct_ss_of_assembly (m : Assembly) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  not_correct_ss_of_exists_product (product_of_assembly m)

end BPSW.MasterAssembly
#check @BPSW.MasterAssembly.product_of_draw
#print axioms BPSW.MasterAssembly.product_of_draw
#check @BPSW.MasterAssembly.product_of_assembly
#print axioms BPSW.MasterAssembly.product_of_assembly
#check @BPSW.MasterAssembly.not_correct_ss_of_assembly
#print axioms BPSW.MasterAssembly.not_correct_ss_of_assembly
