import BPSW.PrimitiveCrt

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt

namespace BPSW.PrimitivePower

variable {S : Finset ℕ}

/-- The product modulus is a unit whenever every single residue is. -/
theorem unit_of_coordinates (n : ℕ) (u : ∀ p : ℕ, (ZMod p)ˣ)
    (hu : ∀ p ∈ S, (u p : ZMod p) = n) :
    ∃ a : (ZMod (modulus S))ˣ, (a : ZMod (modulus S)) = n := by
  have hc : n.Coprime (modulus S) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply (ZMod.isUnit_iff_coprime _ _).mp
    exact ⟨u p,hu p hp⟩
  exact (ZMod.isUnit_iff_coprime _ _).mpr hc

theorem at_nat (h : Primes S) (z : Word) (n : ℕ) (u : ∀ p : ℕ, (ZMod p)ˣ)
    (hu : ∀ p ∈ S, (u p : ZMod p) = n) :
    character h z (n : ZMod (modulus S)) =
      ∏ p ∈ S, z p (Additive.ofMul (u p)) := by
  obtain ⟨a,ha⟩ := unit_of_coordinates n u hu
  rw [← ha, unit_value, ← Finset.prod_coe_sort S (fun p => z p (Additive.ofMul (u p)))]
  apply Finset.prod_congr rfl
  intro p _
  rw [show split h a p = u p.val from Units.ext
    ((split_nat h a n ha p).trans (hu p.val p.property).symm)]

noncomputable def active (S : Finset ℕ) (z : Word) (j : ℕ) : Finset ℕ :=
  S.filter fun p => (z p) ^ j ≠ 1

/-- The nonprincipal coordinates of a power give its exact primitive
modulus. On integers prime to the original labels the primitive
character equals the power of the full product. -/
theorem exists_character (h : Primes S) (z : Word) (j : ℕ) :
    ∃ χ : DirichletCharacter ℂ (modulus (active S z j)), χ.IsPrimitive ∧
      ∀ (n : ℕ) (u : ∀ p : ℕ, (ZMod p)ˣ), (∀ p ∈ S, (u p : ZMod p) = n) →
        χ (n : ZMod (modulus (active S z j))) =
          (∏ p ∈ S, z p (Additive.ofMul (u p))) ^ j := by
  have sub : active S z j ⊆ S := Finset.filter_subset _ _
  have ht : Primes (active S z j) := fun p hp => h p (sub hp)
  let y : Word := fun p => (z p) ^ j
  refine ⟨character ht y, primitive ht y (fun _ hp => (Finset.mem_filter.mp hp).2), ?_⟩
  intro n u hu
  rw [at_nat ht y n u (fun p hp => hu p (sub hp)), ← Finset.prod_pow]
  simp_rw [← AddChar.pow_apply]
  apply Finset.prod_subset sub
  intro p hp hnot
  have he : z p ^ j = 1 := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨hp,hn⟩)
  unfold y
  rw [he, AddChar.one_apply]

/-- Transfer a large powered mean to the conductor count. The twist
is fixed across the candidate conductors. -/
theorem transfer {ι : Type*} [Fintype ι] (h : Primes S) (z : Word) (j : ℕ)
    (b : ι → ℕ) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (hu : ∀ p ∈ S, ∀ i, (u p i : ZMod p) = b i)
    (t : ι → ℂ) {H : ℝ}
    (hlarge : H ≤ ‖∑ i, (t i * ∏ p ∈ S, z p (Additive.ofMul (u p i))) ^ j‖) :
    ∃ χ : DirichletCharacter ℂ (modulus (active S z j)), χ.IsPrimitive ∧
      H ≤ ‖∑ i, t i ^ j * χ (b i : ZMod (modulus (active S z j)))‖ := by
  obtain ⟨χ,hχ,he⟩ := exists_character h z j
  refine ⟨χ,hχ,?_⟩
  have eq (i : ι) := he (b i) (fun p => u p i) (fun p hp => hu p hp i)
  simp_rw [eq, ← mul_pow]
  exact hlarge

end BPSW.PrimitivePower

#check @BPSW.PrimitivePower.unit_of_coordinates
#check @BPSW.PrimitivePower.at_nat
#check @BPSW.PrimitivePower.exists_character
#check @BPSW.PrimitivePower.transfer
#print axioms BPSW.PrimitivePower.unit_of_coordinates
#print axioms BPSW.PrimitivePower.at_nat
#print axioms BPSW.PrimitivePower.exists_character
#print axioms BPSW.PrimitivePower.transfer
