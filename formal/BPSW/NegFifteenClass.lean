import BPSW.OldProjection
import BPSW.NegFifteenTrial

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.NegFifteenClass

open NegFifteenPhysical NegFifteenProduct NegFifteenFullNeighbours NegFifteenTrial
open OldPowerImage OldProjection OldQuotient

abbrev Char (n : ℕ) := AddChar (Additive (ZMod n)ˣ) ℂ

variable {d Q R : ℕ}

def labels (K : Subgroup (ZMod Q)ˣ) (E : ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (i : ℕ) : oldGroup (ZMod d)ˣ K E :=
  (u i, QuotientGroup.mk' (powerImage K E) (v i))

def pure (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (K : Subgroup (ZMod Q)ˣ) (e : ℝ) : Prop :=
  ∀ (ψ : Char d) (ν : Char Q),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (v i))‖ ^ 2) ≤ e →
    ∀ z ∈ K, ν (Additive.ofMul z) = 1

def mixed (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (r : ℕ → (ZMod R)ˣ) (e : ℝ) (M : ℕ) : Prop :=
  ∃ (ψ : Char d) (ν : Char Q) (χ : Char R),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (v i)) *
      χ (Additive.ofMul (r i))‖ ^ 2) < e ∧ M < orderOf χ

theorem pure_lift (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (r : ℕ → (ZMod R)ˣ) (K : Subgroup (ZMod Q)ˣ) (e : ℝ) (hp : pure B u v K e)
    (χ : AddChar (Additive (V d Q R)) ℂ) (hχ : pull (rough d Q R) χ = 1)
    (he : (∑ i ∈ B, ‖1 - χ (Additive.ofMul (u i, v i, r i))‖ ^ 2) ≤ e) :
    ∀ z ∈ {y : V d Q R | y.1 = 1 ∧ y.2.1 ∈ K}, χ (Additive.ofMul z) = 1 := by
  have hn := hp (pull (paidIn d Q R) χ) (pull (labelIn d Q R) χ) (by
    simp only [decompose χ, hχ, AddChar.one_apply, mul_one] at he
    exact he)
  intro z hz
  rw [decompose χ z, hχ, hn _ hz.2, hz.1]
  simp

/-- Arithmetic input supplied by the prime list for class C. -/
structure Eligible (B : Finset ℕ) (t a R : ℕ) (K : Subgroup (ZMod Q)ˣ) (E : ℕ)
    (C : oldGroup (ZMod d)ˣ K E) : Prop where
  outside : a ∉ B
  prime : a.Prime ∧ 13 < a ∧ Residues a
  paid : (a : ZMod d) * (C.1 : ZMod d) = t
  lift : ∃ z : (ZMod Q)ˣ, (a : ZMod Q) * (z : ZMod Q) + 1 = 0 ∧
    QuotientGroup.mk' (powerImage K E) z = C.2
  split : ∃ m j : ℕ, a ^ 2 - 1 = m * j * R ∧ m.Coprime j ∧ (m * j).Coprime R ∧
    m ∣ d ∧ j ∣ Q ∧ j ∣ a + 1

variable [NeZero d] [NeZero Q]

/-- Numerical comparison for the two quotients. -/
def Gap (B : Finset ℕ) (p q e : ℝ) (L t₀ E R : ℕ) [NeZero R]
    (K : Subgroup (ZMod Q)ˣ) (d : ℕ) [NeZero d] : Prop :=
  let G := oldGroup (ZMod d)ˣ K E
  let H := lateGroup (ZMod R)ˣ E
  (∃ D : ℝ, 0 < D ∧ (B.card : ℝ) * (2*p*Fintype.card H) ≤ D / 4 ∧
    (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1 / 4) ∧
  (Fintype.card (V d Q R) : ℝ) *
    ((1-q)^B.card + Real.exp (-(q*(1-q)*e)/2)) <
  (Fintype.card (G × H) : ℝ) * ((1-q)^t₀ *
    (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L)

/-- No auxiliary modulus or rough character occurs in the choice of g. -/
theorem class_or_mixed (B : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (K : Subgroup (ZMod Q)ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (ho : ∀ x : (ZMod d)ˣ, ∃ n : ℕ, Odd n ∧ (x ^ L) ^ n = 1)
    (e : ℝ) (hpure : pure B u v K ((E : ℝ)^2 * e)) :
    ∃ (g : oldGroup (ZMod d)ˣ K E) (t₀ : ℕ),
      (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) ∧
      2 ^ t₀ ≤ Fintype.card (oldGroup (ZMod d)ˣ K E) ∧
      ∀ (a R : ℕ) [NeZero R] (r : ℕ → (ZMod R)ˣ),
        (∀ i ∈ B, (r i : ZMod R) = i) → Eligible B t a R K E (g^L) →
        Gap B p q e L t₀ E R K d →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨ mixed B u v r e M := by
  obtain ⟨g, t₀, hg, ht₀, h⟩ :=
    witness_or_rough B (labels K E u v) t d Q hB hOld hd ht ht2 p hp hp1 L heq hq hq1
  refine ⟨g, t₀, hg, ht₀, ?_⟩
  intro a R _ r hr ha hgap
  obtain ⟨z, hz, hclass⟩ := ha.lift
  obtain ⟨n, hn, hpow⟩ := ho g.1
  let H := lateGroup (ZMod R)ˣ E
  let w : Trial B (labels K E u v) (g^L) t d Q a R H := {
    π := project K E
    onto := project_onto K E
    u := fun i => (u i, v i, r i)
    y := ((g^L).1, z, 1)
    agree := fun _ _ => rfl
    target := by
      change (((g^L).1, QuotientGroup.mk' (powerImage K E) z),
        QuotientGroup.mk' (powerImage (⊤ : Subgroup (ZMod R)ˣ) E) 1) = _
      rw [hclass, map_one]
    lift := fun i hi => ⟨hu i hi, hv i hi, hr i hi⟩
    order := ⟨n, hn, by
      change (↑(g.1 ^ L) : ZMod d) ^ n = 1
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]⟩
    paid := ha.paid
    successor := hz
    last := rfl
    outside := ha.outside
    prime := ha.prime
    split := ha.split }
  obtain ⟨⟨D, hD, hs, hx⟩, hgap'⟩ := hgap
  have he (x : H) : x ^ L = 1 := by
    obtain ⟨j, hj⟩ := hL
    rw [hj, pow_mul, late_pow, one_pow]
  rcases h a R H w D e E M _ hD hs hx he hgap' hm (project_root K E)
      (pure_lift B u v r K _ hpure) with hhit | ⟨χ, hχ, hlarge⟩
  · exact Or.inl hhit
  · refine Or.inr ⟨pull (paidIn d Q R) χ, pull (labelIn d Q R) χ,
      pull (rough d Q R) χ, ?_, hlarge⟩
    simp only [decompose χ] at hχ
    exact hχ

end BPSW.NegFifteenClass
#check @BPSW.NegFifteenClass.pure_lift
#print axioms BPSW.NegFifteenClass.pure_lift
#check @BPSW.NegFifteenClass.class_or_mixed
#print axioms BPSW.NegFifteenClass.class_or_mixed
