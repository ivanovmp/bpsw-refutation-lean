import BPSW.OldPower
import BPSW.NegFifteenPhysical

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.NegFifteenTrial

open NegFifteenPhysical NegFifteenProduct NegFifteenFullNeighbours OldHit OldPower OldQuotient

/-- Include the last coordinate of the three-factor group. -/
def rough (d Q R : ℕ) : (ZMod R)ˣ →* V d Q R where
  toFun x := (1, 1, x)
  map_one' := rfl
  map_mul' x y := by simp


/-- The projections used in the mixed-character estimate. -/
def paidIn (d Q R : ℕ) : (ZMod d)ˣ →* V d Q R where
  toFun x := (x, 1, 1)
  map_one' := rfl
  map_mul' x y := by simp

def labelIn (d Q R : ℕ) : (ZMod Q)ˣ →* V d Q R where
  toFun x := (1, x, 1)
  map_one' := rfl
  map_mul' x y := by simp

theorem decompose {d Q R : ℕ} (χ : AddChar (Additive (V d Q R)) ℂ) (x : V d Q R) :
    χ (Additive.ofMul x) =
      pull (paidIn d Q R) χ (Additive.ofMul x.1) *
      pull (labelIn d Q R) χ (Additive.ofMul x.2.1) *
      pull (rough d Q R) χ (Additive.ofMul x.2.2) := by
  have he : x = paidIn d Q R x.1 * labelIn d Q R x.2.1 * rough d Q R x.2.2 := by
    ext <;> simp [paidIn, labelIn, rough]
  calc
    _ = χ (Additive.ofMul (paidIn d Q R x.1) + Additive.ofMul (labelIn d Q R x.2.1) +
        Additive.ofMul (rough d Q R x.2.2)) :=
      congrArg (fun z => χ (Additive.ofMul z)) he
    _ = _ := by rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; rfl

variable {G : Type} [CommGroup G] [Fintype G]

/-- The arithmetic and projection data of one possible auxiliary prime.
The group G and the old labels are fixed before the prime is chosen. -/
structure Trial (B : Finset ℕ) (b : ℕ → G) (C : G)
    (t d Q a R : ℕ) (H : Type) [CommGroup H] where
  π : V d Q R →* G × H
  onto : Function.Surjective π
  u : ℕ → V d Q R
  y : V d Q R
  agree : ∀ i ∈ B, (π (u i)).1 = b i
  target : π y = (C, 1)
  lift : ∀ i ∈ B, ((u i).1 : ZMod d) = i ∧
    ((u i).2.1 : ZMod Q) = i ∧ ((u i).2.2 : ZMod R) = i
  order : ∃ e : ℕ, Odd e ∧ (y.1 : ZMod d) ^ e = 1
  paid : (a : ZMod d) * (y.1 : ZMod d) = t
  successor : (a : ZMod Q) * (y.2.1 : ZMod Q) + 1 = 0
  last : y.2.2 = 1
  outside : a ∉ B
  prime : a.Prime ∧ 13 < a ∧ Residues a
  split : ∃ M J : ℕ, a ^ 2 - 1 = M * J * R ∧ M.Coprime J ∧ (M * J).Coprime R ∧
    M ∣ d ∧ J ∣ Q ∧ J ∣ a + 1

/-- Before any auxiliary prime is selected, fix a represented class g
and a loss t₀. Every eligible trial supplies a literal product witness
or a near character of large order at the last coordinate. -/
theorem witness_or_rough (B : Finset ℕ) (b : ℕ → G) (t d Q : ℕ)
    [NeZero d] [NeZero Q]
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1) :
    ∃ (g : G) (t₀ : ℕ), (∃ J ⊆ B, (∏ i ∈ J, b i) = g) ∧ 2 ^ t₀ ≤ Fintype.card G ∧
      ∀ (a R : ℕ) [NeZero R] (H : Type) [CommGroup H] [Fintype H]
        (w : Trial B b (g^L) t d Q a R H) (D e : ℝ) (E M : ℕ) (K : Set (V d Q R)),
        0 < D → (B.card : ℝ) * (2*p*Fintype.card H) ≤ D / 4 →
        (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1 / 4 → (∀ h : H, h ^ L = 1) →
        (Fintype.card (V d Q R) : ℝ) *
          ((1-q)^B.card + Real.exp (-(q*(1-q)*e)/2)) <
        (Fintype.card (G × H) : ℝ) * ((1-q)^t₀ *
          (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L) →
        (∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) →
        (∀ x : V d Q R, w.π x = 1 → ∃ z ∈ K, z ^ E = x) →
        (∀ ψ : AddChar (Additive (V d Q R)) ℂ, pull (rough d Q R) ψ = 1 →
          (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (w.u i))‖ ^ 2) ≤ (E : ℝ)^2 * e →
          ∀ z ∈ K, ψ (Additive.ofMul z) = 1) →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨
          ∃ χ : AddChar (Additive (V d Q R)) ℂ,
            (∑ i ∈ B, ‖1 - χ (Additive.ofMul (w.u i))‖ ^ 2) < e ∧
            M < orderOf (pull (rough d Q R) χ) := by
  obtain ⟨g, t₀, hg, ht₀, h⟩ := hit_or_near B p b hp hp1 L heq hq hq1
  refine ⟨g, t₀, hg, ht₀, ?_⟩
  intro a R _ H _ _ w D e E M K hD hs hx he hgap hm hpre hpure
  rcases h H D hD hs hx he (V d Q R) w.π w.onto w.u w.y e w.agree w.target hgap with
    ⟨A, hA, hne, hprod⟩ | ⟨χ, hχ, hker⟩
  · obtain ⟨n, hn, ho⟩ := w.order
    obtain ⟨m, j, hsplit, hc, hc', hmd, hjQ, hja⟩ := w.split
    exact Or.inl ⟨A, hA, witness_of_hit w.u w.y (fun i hi => w.lift i (hA hi))
      hprod ho w.paid w.successor w.last hne (fun ha => w.outside (hA ha)) w.prime
      (fun i hi => hB i (hA hi)) hd ht ht2 hn (fun i hi => hOld i (hA hi))
      hsplit hc hc' hmd hjQ hja⟩
  · exact Or.inr ⟨χ, hχ, rough_order B w.u w.π (rough d Q R) K E M e hm hpre hpure χ hχ hker⟩

end BPSW.NegFifteenTrial

#check @BPSW.NegFifteenTrial.decompose
#print axioms BPSW.NegFifteenTrial.decompose
#check @BPSW.NegFifteenTrial.witness_or_rough
#print axioms BPSW.NegFifteenTrial.witness_or_rough
