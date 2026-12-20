import BPSW.WordPad

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower BPSW.WordPad
open BPSW.LocalPrescription

namespace BPSW.MixPrimitive

/-- A positive power below the first character's order leaves a nonempty
primitive conductor for the ratio on disjoint CRT factors. -/
theorem exists_character_ratio_pow {T U : Finset ℕ} (hT : Primes T) (hU : Primes U)
    (hdis : Disjoint T U) (χ : NegFifteenClass.Char (modulus T))
    (μ : NegFifteenClass.Char (modulus U)) {k : ℕ} (hk : 0 < k) (horder : k < orderOf χ) :
    ∃ S : Finset ℕ, S ⊆ T ∪ U ∧ S.Nonempty ∧
      ∃ η : DirichletCharacter ℂ (modulus S), η.IsPrimitive ∧
        ∀ (n : ℕ) (x : (ZMod (modulus T))ˣ) (y : (ZMod (modulus U))ˣ),
          (x : ZMod (modulus T)) = n → (y : ZMod (modulus U)) = n →
          η (n : ZMod (modulus S)) = (χ (Additive.ofMul x) / μ (Additive.ofMul y)) ^ k := by
  let I := T ∪ U
  let z : Word := pad hT χ / pad hU μ
  let S := active I z k
  have hI : Primes I := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hT p) (hU p)
  have hS : S ⊆ I := Finset.filter_subset _ _
  have hNonempty : S.Nonempty := by
    by_contra hEmpty
    have hPoint (p : T) : (z p.val) ^ k = 1 := by
      by_contra hActive
      exact hEmpty ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_union_left U p.property, hActive⟩⟩
    have hPow : χ ^ k = 1 := by
      apply LocalVector.injective (split hT).symm
      funext p
      have hpU : p.val ∉ U := fun hp => Finset.disjoint_left.mp hdis p.property hp
      have hz : z p.val = localChar (split hT).symm p χ := by
        change pad hT χ p.val / pad hU μ p.val = _
        rw [pad_off hU μ hpU]
        exact (div_one (pad hT χ p.val)).trans (pad_on hT χ p.property)
      change localChar (split hT).symm p (χ ^ k) = localChar (split hT).symm p 1
      rw [map_pow, map_one, ← hz]
      exact hPoint p
    exact (pow_ne_one_of_lt_orderOf hk.ne' horder) hPow
  obtain ⟨η, hPrimitive, hEta⟩ := PrimitivePower.exists_character hI z k
  refine ⟨S, hS, hNonempty, η, hPrimitive, ?_⟩
  intro n x y hx hy
  let u (p : ℕ) : (ZMod p)ˣ :=
    if hp : p ∈ T then split hT x ⟨p, hp⟩
    else if hp : p ∈ U then split hU y ⟨p, hp⟩
    else 1
  have huT (p : ℕ) (hp : p ∈ T) : (u p : ZMod p) = n := by
    simpa only [u, dif_pos hp] using split_nat hT x n hx ⟨p, hp⟩
  have huU (p : ℕ) (hp : p ∈ U) : (u p : ZMod p) = n := by
    have hn : p ∉ T := fun h => Finset.disjoint_left.mp hdis h hp
    simpa only [u, dif_neg hn, dif_pos hp] using split_nat hU y n hy ⟨p, hp⟩
  have huI (p : ℕ) (hp : p ∈ I) : (u p : ZMod p) = n :=
    (Finset.mem_union.mp hp).elim (huT p) (huU p)
  rw [hEta n u huI]
  congr 1
  change (∏ p ∈ I, (pad hT χ p / pad hU μ p) (Additive.ofMul (u p))) = _
  simp_rw [AddChar.div_apply']
  rw [Finset.prod_div_distrib,
    prod_eval hT χ I Finset.subset_union_left x u n hx huT,
    prod_eval hU μ I Finset.subset_union_right y u n hy huU]

end BPSW.MixPrimitive

#check @BPSW.MixPrimitive.exists_character_ratio_pow
#print axioms BPSW.MixPrimitive.exists_character_ratio_pow
