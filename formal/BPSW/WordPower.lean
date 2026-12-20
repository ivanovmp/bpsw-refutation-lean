import BPSW.PrimitivePower
import BPSW.OrderSurvive

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower

namespace BPSW.WordPower

abbrev C (p : ℕ) := AddChar (Additive (ZMod p)ˣ) ℂ

theorem card (p : ℕ) (hp : p.Prime) : Nat.card (C p) = p - 1 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  unfold C
  rw [Nat.card_eq_fintype_card, AddChar.card_eq, Fintype.card_congr
    (Additive.ofMul : (ZMod p)ˣ ≃ Additive (ZMod p)ˣ).symm,
    ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- A word from each completion is padded by 1 away from its own labels.
Only unforced labels in both draws count as shared losses. -/
theorem many (S a b F : Finset ℕ) (hS : Primes S) (ha : a ∪ F ⊆ S)
    (u v : Word) (hv : ∀ p ∉ b ∪ F, v p = 1)
    {X L : ℕ} (hX : 0 < X) (hL : 0 < L)
    (hs : ∀ p ∈ S, p ≤ X)
    (hf : ∀ p ∈ F, orderOf (u p) ≤ L)
    (j e : ℕ)
    (hgap : L ^ F.card * X ^ (a ∩ b).card * (∏ p ∈ a ∪ F, Nat.gcd (p - 1) j) *
        X ^ e < ∏ p ∈ a ∪ F, orderOf (u p)) :
    e < (active S (u / v) j).card := by
  letI : ∀ p, Fintype (C p) := fun _ => Fintype.ofFinite _
  have sub : (a ∪ F) ∩ (b \ F) ⊆ a ∩ b := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp h2
    exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp h1).resolve_right hn,hb⟩
  have hc (p) (hp : p ∈ a ∪ F) : Nat.card (C p) ≤ X :=
    (card p (hS p (ha hp))).le.trans ((Nat.sub_le _ _).trans (hs _ (ha hp)))
  have ht : (∏ p ∈ a ∪ F, Nat.gcd (Nat.card (C p)) j) =
      ∏ p ∈ a ∪ F, Nat.gcd (p - 1) j :=
    Finset.prod_congr rfl fun p hp => by rw [card p (hS p (ha hp))]
  have hy (p) (_ : p ∈ a ∪ F) (hn : p ∉ F) (hb : p ∉ b \ F) : v p = 1 := by
    apply hv
    intro hp
    exact hb (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hp).resolve_right hn,hn⟩)
  have he := OrderSurvive.survivors (G := C) (a ∪ F) F (b \ F) u v j L X e hX hc
    (fun p _ hp => hf p hp) hy
  have hdec : (fun a b : ℕ => Classical.propDecidable (a = b) : DecidableEq ℕ) =
      instDecidableEqNat := Subsingleton.elim _ _
  rw [hdec] at he
  refine lt_of_lt_of_le (he ?_) (Finset.card_le_card (Finset.filter_subset_filter _ ha))
  rw [ht]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.pow_le_pow_right hL (Finset.card_le_card Finset.inter_subset_right))
      (Nat.pow_le_pow_right hX (Finset.card_le_card sub))))) hgap

/-- The active factors of a ratio lie on the two unforced draws. -/
theorem subset (S a b F : Finset ℕ) (u v : Word)
    (hu : ∀ p ∉ a ∪ F, u p = 1) (hv : ∀ p ∉ b ∪ F, v p = 1)
    (he : ∀ p ∈ F, u p = v p) (j : ℕ) :
    active S (u / v) j ⊆ a ∪ b := by
  intro p hp
  by_contra hn
  have eq : u p = v p := by
    by_cases h : p ∈ F
    · exact he p h
    · obtain ⟨hna,hnb⟩ := Finset.notMem_union.mp hn
      rw [hu p (by simp [hna,h]), hv p (by simp [hnb,h])]
  exact (Finset.mem_filter.mp hp).2 (by simp [Pi.div_apply, eq])

theorem span (S T : Finset ℕ) {w X e k : ℕ} (hsub : T ⊆ S)
    (hw : 0 < w) (hX : 0 < X) (hS : ∀ p ∈ S, w ≤ p ∧ p ≤ X)
    (hlo : e < T.card) (hhi : T.card ≤ k) :
    w ^ (e+1) ≤ modulus T ∧ modulus T ≤ X ^ k := by
  constructor
  · calc
      _ ≤ w ^ T.card := Nat.pow_le_pow_right hw hlo
      _ = ∏ _p ∈ T, w := by simp
      _ ≤ _ := Finset.prod_le_prod' fun p hp => (hS p (hsub hp)).1
  · calc
      _ ≤ ∏ _p ∈ T, X := Finset.prod_le_prod' fun p hp => (hS p (hsub hp)).2
      _ = X ^ T.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right hX hhi

end BPSW.WordPower

#check @BPSW.WordPower.card
#check @BPSW.WordPower.many
#check @BPSW.WordPower.subset
#check @BPSW.WordPower.span
#print axioms BPSW.WordPower.card
#print axioms BPSW.WordPower.many
#print axioms BPSW.WordPower.subset
#print axioms BPSW.WordPower.span
