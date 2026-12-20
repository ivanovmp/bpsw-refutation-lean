import BPSW.WordPad

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.LocalPrescription BPSW.NegFifteenSupport

namespace BPSW.MixCount

private theorem local_card_kernel (p : ℕ) (hp : p.Prime) (m : ℕ) :
    Nat.card {x : WordPower.C p // x ^ m = 1} ≤ Nat.gcd (p - 1) m := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsCyclic (WordPower.C p) := LocalVector.cyclic ((ZMod p)ˣ)
  let d := Nat.gcd (p - 1) m
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m (Nat.sub_pos_of_lt hp.one_lt)
  have he (x : WordPower.C p) : x ^ m = 1 ↔ x ^ d = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
    have hn : orderOf x ∣ p - 1 := by
      simpa only [WordPower.card p hp] using orderOf_dvd_natCard x
    exact ⟨Nat.dvd_gcd hn, fun h => h.trans (Nat.gcd_dvd_right _ _)⟩
  letI : Fintype {x : WordPower.C p // x ^ d = 1} := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.subtypeEquivRight he), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hd

variable {T : Finset ℕ}

/-- The global m-torsion embeds in the product of the local m-torsion groups. -/
theorem card_power_kernel (hT : Primes T) (m : ℕ) :
    Nat.card {ν : NegFifteenClass.Char (modulus T) // ν ^ m = 1} ≤
      ∏ p ∈ T, Nat.gcd (p - 1) m := by
  let f (ν : {ν : NegFifteenClass.Char (modulus T) // ν ^ m = 1}) (p : T) :
      {x : WordPower.C p.val // x ^ m = 1} :=
    ⟨localChar (split hT).symm p ν.val, by rw [← map_pow, ν.property, map_one]⟩
  have hf : Function.Injective f := by
    intro ν μ h
    apply Subtype.ext
    apply LocalVector.injective (split hT).symm
    funext p
    exact congrArg Subtype.val (congrFun h p)
  calc
    _ ≤ Nat.card (∀ p : T, {x : WordPower.C p.val // x ^ m = 1}) :=
      Nat.card_le_card_of_injective f hf
    _ = ∏ p : T, Nat.card {x : WordPower.C p.val // x ^ m = 1} := Nat.card_pi
    _ ≤ ∏ p : T, Nat.gcd (p.val - 1) m :=
      Finset.prod_le_prod' fun p _ => local_card_kernel p.val (hT _ p.property) m
    _ = _ := Finset.prod_coe_sort T (fun p => Nat.gcd (p - 1) m)

/-- Translating a nonempty power fibre by any of its elements embeds it
in the kernel. -/
theorem card_power_fiber (hT : Primes T) (m : ℕ) (μ : NegFifteenClass.Char (modulus T)) :
    Nat.card {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ} ≤
      ∏ p ∈ T, Nat.gcd (p - 1) m := by
  by_cases he : Nonempty {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ}
  · obtain ⟨ν, hν⟩ := he.some
    let f (x : {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ}) :
        {ν : NegFifteenClass.Char (modulus T) // ν ^ m = 1} :=
      ⟨x.val / ν, by rw [div_pow x.val ν m, x.property, hν, div_self']⟩
    refine (Nat.card_le_card_of_injective f ?_).trans (card_power_kernel hT m)
    intro x y h
    apply Subtype.ext
    exact div_left_inj.mp (congrArg Subtype.val h)
  · letI : IsEmpty {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ} :=
      not_nonempty_iff.mp he
    simp

/-- Count characters whose product of local orders is at most L. -/
theorem count (hT : Primes T) (S : Finset (NegFifteenClass.Char (modulus T))) (L : ℕ)
    (h : ∀ ν ∈ S, mass (split hT).symm ν ≤ L) :
    S.card ≤ L ^ 3 * 2 ^ T.card := by
  letI : ∀ p : T, Fintype ((ZMod p.val)ˣ) := fun _ => Fintype.ofFinite _
  letI : ∀ p : T, IsCyclic ((ZMod p.val)ˣ) := fun p => by
    letI : Fact p.val.Prime := ⟨hT _ p.property⟩
    infer_instance
  have hb : ∀ ν ∈ S, (mass (split hT).symm ν : ℝ) ≤ (L : ℝ) :=
    fun ν hν => Nat.cast_le.mpr (h ν hν)
  have hCount := LocalVector.count (split hT).symm S (Nat.cast_nonneg L) hb
  rw [Fintype.card_coe] at hCount
  exact_mod_cast hCount

/-- Count characters whose m-th powers have bounded product of local orders. -/
theorem count_power (hT : Primes T) (S : Finset (NegFifteenClass.Char (modulus T))) (m L : ℕ)
    (h : ∀ ν ∈ S, mass (split hT).symm (ν ^ m) ≤ L) :
    S.card ≤ L ^ 3 * 2 ^ T.card * (∏ p ∈ T, Nat.gcd (p - 1) m) := by
  let f (ν : NegFifteenClass.Char (modulus T)) := ν ^ m
  have hImage : (S.image f).card ≤ L ^ 3 * 2 ^ T.card := by
    apply count hT _ L
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
    exact h ν hν
  have hFiber (μ : NegFifteenClass.Char (modulus T)) :
      (S.filter fun ν => f ν = μ).card ≤ ∏ p ∈ T, Nat.gcd (p - 1) m := by
    let g (ν : ↥(S.filter fun ν => f ν = μ)) :
        {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ} :=
      ⟨ν.val, (Finset.mem_filter.mp ν.property).2⟩
    have hg : Function.Injective g := by
      intro x y ht
      apply Subtype.ext
      exact congrArg (fun u : {ν : NegFifteenClass.Char (modulus T) // ν ^ m = μ} => u.val) ht
    have hCard := (Nat.card_le_card_of_injective g hg).trans (card_power_fiber hT m μ)
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hCard
  calc
    _ = ∑ μ ∈ S.image f, (S.filter fun ν => f ν = μ).card := Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _μ ∈ S.image f, ∏ p ∈ T, Nat.gcd (p - 1) m :=
      Finset.sum_le_sum fun μ _ => hFiber μ
    _ = (S.image f).card * (∏ p ∈ T, Nat.gcd (p - 1) m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hImage

end BPSW.MixCount

#check @BPSW.MixCount.card_power_kernel
#check @BPSW.MixCount.card_power_fiber
#check @BPSW.MixCount.count
#check @BPSW.MixCount.count_power
#print axioms BPSW.MixCount.card_power_kernel
#print axioms BPSW.MixCount.card_power_fiber
#print axioms BPSW.MixCount.count
#print axioms BPSW.MixCount.count_power
