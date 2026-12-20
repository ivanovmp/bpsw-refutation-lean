import BPSW.NegFifteenSingle

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.NegFifteenPhysical

open NegFifteenProduct NegFifteenFullNeighbours

/-- The three groups of unit residues on which the old product is prescribed. -/
abbrev V (d Q R : ℕ) := (ZMod d)ˣ × (ZMod Q)ˣ × (ZMod R)ˣ

private theorem projected_product {K : Type*} [CommMonoid K] {m : ℕ}
    (A : Finset ℕ) (u : ℕ → K) (y : K) (f : K →* ZMod m)
    (hu : ∀ p ∈ A, f (u p) = (p : ZMod m))
    (hHit : ∏ p ∈ A, u p = y) :
    f y = (((∏ p ∈ A, p) : ℕ) : ZMod m) := by
  rw [← hHit, map_prod, Nat.cast_prod]
  exact Finset.prod_congr rfl hu

/-- A hit on the group of unit residues gives the reductions of the
same integer product on each of its three coordinates. -/
theorem projections_of_hit {A : Finset ℕ} {d Q R : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y) :
    (↑y.1 : ZMod d) = (((∏ p ∈ A, p) : ℕ) : ZMod d) ∧
    (↑y.2.1 : ZMod Q) = (((∏ p ∈ A, p) : ℕ) : ZMod Q) ∧
    (↑y.2.2 : ZMod R) = (((∏ p ∈ A, p) : ℕ) : ZMod R) := by
  let fd : V d Q R →* ZMod d :=
    (Units.coeHom (ZMod d)).comp (MonoidHom.fst _ _)
  let fQ : V d Q R →* ZMod Q :=
    ((Units.coeHom (ZMod Q)).comp (MonoidHom.fst _ _)).comp (MonoidHom.snd _ _)
  let fR : V d Q R →* ZMod R :=
    ((Units.coeHom (ZMod R)).comp (MonoidHom.snd _ _)).comp (MonoidHom.snd _ _)
  exact ⟨projected_product A u y fd (fun p hp => (hu p hp).1) hHit,
    projected_product A u y fQ (fun p hp => (hu p hp).2.1) hHit,
    projected_product A u y fR (fun p hp => (hu p hp).2.2) hHit⟩

/-- The exact target and its order on the first coordinate yield the
four integer conditions of the one-prime product witness. -/
theorem integer_conditions_of_hit {A : Finset ℕ} {a t d Q R e : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y)
    (hOrder : (↑y.1 : ZMod d) ^ e = 1)
    (hPaid : (a : ZMod d) * (↑y.1 : ZMod d) = (t : ZMod d))
    (hSuccessor : (a : ZMod Q) * (↑y.2.1 : ZMod Q) + 1 = 0)
    (hRough : y.2.2 = 1) :
    (a * (∏ p ∈ A, p) ≡ t [MOD d]) ∧
    ((∏ p ∈ A, p) ^ e ≡ 1 [MOD d]) ∧
    Q ∣ a * (∏ p ∈ A, p) + 1 ∧
    ((∏ p ∈ A, p) ≡ 1 [MOD R]) := by
  obtain ⟨hd, hQ, hR⟩ := projections_of_hit u y hu hHit
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul, ← hd] using hPaid
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, ← hd] using hOrder
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hQ] using hSuccessor
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_one, ← hR, hRough, Units.val_one]

/-- A hit on the prescribed old product completes the arithmetic
witness when the one-prime hypotheses hold. -/
theorem witness_of_hit {A : Finset ℕ} {a t d Q M J R e : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y)
    (hOrder : (↑y.1 : ZMod d) ^ e = 1)
    (hPaid : (a : ZMod d) * (↑y.1 : ZMod d) = (t : ZMod d))
    (hSuccessor : (a : ZMod Q) * (↑y.2.1 : ZMod Q) + 1 = 0)
    (hRough : y.2.2 = 1)
    (hA : A.Nonempty) (hout : a ∉ A) (ha : a.Prime ∧ 13 < a ∧ Residues a)
    (hp : ∀ p ∈ A, p.Prime ∧ 13 < p ∧ Residues p)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (htarget : Residues t)
    (ht2 : t ^ 2 ≡ 1 [MOD d]) (he : Odd e)
    (hOld : ∀ p ∈ A, OldConditions p t d Q)
    (hs : a ^ 2 - 1 = M * J * R) (hc : M.Coprime J) (hc' : (M * J).Coprime R)
    (hM : M ∣ d) (hJ : J ∣ Q) (hj : J ∣ a + 1) :
    ProductWitness A {a} t d Q := by
  obtain ⟨ht, hP, hQ, hr⟩ :=
    integer_conditions_of_hit u y hu hHit hOrder hPaid hSuccessor hRough
  exact NegFifteenSingle.witness hA hout ha hp hd htarget ht ht2 he hP hQ hOld
    hs hc hc' hM hJ hj hr

end BPSW.NegFifteenPhysical

#check @BPSW.NegFifteenPhysical.projections_of_hit
#check @BPSW.NegFifteenPhysical.integer_conditions_of_hit
#check @BPSW.NegFifteenPhysical.witness_of_hit
#print axioms BPSW.NegFifteenPhysical.projections_of_hit
#print axioms BPSW.NegFifteenPhysical.integer_conditions_of_hit
#print axioms BPSW.NegFifteenPhysical.witness_of_hit
