import BPSW.LocalPrescription
import BPSW.OldOddPower

set_option Elab.async false
set_option maxHeartbeats 420000
open scoped BigOperators Classical
namespace BPSW.NegFifteenSupport

open NegFifteenClass NegFifteenProduct NegFifteenFullNeighbours OldOddPower
open LocalImage LocalPrescription OldPowerImage OldProjection

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}

noncomputable def mass (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (ν : NegFifteenClass.Char Q) : ℕ :=
  ∏ i, orderOf (localChar ρ i ν)

def pureLarge (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q),
    (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
      ≤ b ∧ H < mass ρ ν

def supported (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    {R : ℕ} (r : ℕ → (ZMod R)ˣ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q) (χ : NegFifteenClass.Char R),
    (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
       χ (Additive.ofMul (r j))‖ ^ 2) ≤ b ∧ H < mass ρ ν

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)] [NeZero d] [NeZero Q]

/-- The arithmetic and numerical inputs required of the prime sieve.
The sieve has to work for the quotient selected by the pure test. -/
def primeLists (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (t E L W total : ℕ) (p q e : ℝ) : Prop :=
  ∀ (m : ι → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ W^2 →
    let K := localImage ρ m
    (powerImage K E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} →
    ∀ (g : oldGroup (ZMod d)ˣ K E) (t₀ : ℕ),
      Odd (orderOf (g ^ L)) → (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) →
      2 ^ t₀ ≤ Fintype.card (oldGroup (ZMod d)ˣ K E) →
      ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U,
        (∀ i ∈ B, (r a i : ZMod (R a)) = i) ∧ Eligible B t a (R a) K E (g ^ L) ∧
        Gap B p q e L t₀ E (R a) K d

/-- For a fixed retained sample the absence of a witness forces many
distinct tags with large local order product. No class is chosen after
the auxiliary prime, and the same rough modulus is used in both tests. -/
theorem witness_or_support (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (hPaid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ L)
    (hLabel : 2 ^ (Monoid.exponent (ZMod Q)ˣ).factorization 2 ∣ L)
    (e b : ℝ) (he : 0 ≤ e) (heb : e ≤ b) (N W H n z : ℕ)
    (hN : (∏ i, Nat.card (AddChar (Additive (G i)) ℂ)) ≤ 2 ^ N)
    (hscale : (N : ℝ)^2 * ((E : ℝ)^2 * e) ≤ b)
    (hn : n ≤ T.card)
    (hgap : ∀ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q),
      (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
        ≤ b → mass ρ ν ≤ W ∨ H < mass ρ ν)
    (htest : ¬ pureLarge ρ B u v b H →
      ∃ Z : Finset ℕ, Z.card ≤ z ∧ ∀ a ∈ T, a ∉ Z →
        ∀ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q)
          (χ : NegFifteenClass.Char (R a)),
        (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
          χ (Additive.ofMul (r a j))‖ ^ 2) < e → M < orderOf χ → H < mass ρ ν)
    (hsieve : primeLists ρ B T u v R r t E L W (n+z) p q e) :
    (∃ a ∈ T, ∃ A ⊆ B, ProductWitness A {a} t d Q) ∨
      ∃ U ⊆ T, n ≤ U.card ∧ ∀ a ∈ U, supported ρ B u v (r a) b H := by
  by_cases hpure : pureLarge ρ B u v b H
  · obtain ⟨ψ, ν, hnear, hbig⟩ := hpure
    refine Or.inr ⟨T, Finset.Subset.rfl, hn, fun a _ => ⟨ψ, ν, 1, ?_, hbig⟩⟩
    simpa only [AddChar.one_apply, mul_one] using hnear
  obtain ⟨Z, hz, hmix⟩ := htest hpure
  obtain ⟨m, hmpos, hprod, hpureK, hindex⟩ :=
    prescribe ρ B u v _ (mul_nonneg (sq_nonneg (E : ℝ)) he) N W E hN (by
      intro ψ ν hψ
      have hh := hψ.trans hscale
      exact (hgap ψ ν hh).resolve_right (fun h => hpure ⟨ψ, ν, hh, h⟩))
  obtain ⟨g, t₀, hodd, hrep, hloss, htrial⟩ :=
    class_or_mixed_of_exponents B t u v (localImage ρ m) hu hv hB hOld hd ht ht2
      p hp hp1 L heq hq hq1 E M hm hL hPaid hLabel e hpureK
  obtain ⟨U, hU, hsize, hall⟩ := hsieve m hmpos hprod hindex g t₀ hodd hrep hloss
  refine or_iff_not_imp_left.mpr fun hno => ⟨U \ Z, (Finset.sdiff_subset.trans hU), ?_, ?_⟩
  · have hh := Finset.le_card_sdiff Z U
    omega
  · intro a ha
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hr, hel, hnum⟩ := hall a hin
    rcases htrial a (R a) (r a) hr hel hnum with hw | ⟨ψ, ν, χ, hnear, ho⟩
    · exact (hno ⟨a, hU hin, hw⟩).elim
    · exact ⟨ψ, ν, χ, hnear.le.trans heb, hmix a (hU hin) hout ψ ν χ hnear ho⟩

end BPSW.NegFifteenSupport
#check @BPSW.NegFifteenSupport.witness_or_support
#print axioms BPSW.NegFifteenSupport.witness_or_support
