import BPSW.PrimitiveSupport
import BPSW.MasterCrt

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PrimitiveCrt

variable {S : Finset ℕ}

theorem mem_of_dvd (h : Primes S) {p : ℕ} (hp : p.Prime) (hd : p ∣ modulus S) :
    p ∈ S := by
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  exact ((Nat.prime_dvd_prime_iff_eq hp (h q hq)).mp hdiv).symm ▸ hq

theorem drop (h : Primes S) (p : S) (x : (ZMod p.val)ˣ)
    (hd : modulus S / p.val ∣ modulus S) :
    ZMod.unitsMap hd (includeAt h p.val x) = 1 := by
  have he : modulus S / p.val = modulus (S.erase p.val) := by
    have hh : modulus (S.erase p.val) * p.val = modulus S :=
      Finset.prod_erase_mul S (fun r => r) p.property
    exact (Nat.div_eq_of_eq_mul_left (h _ p.property).pos hh.symm)
  suffices hh : ∀ (T : Finset ℕ) (ht : Primes T) (hts : T ⊆ S) (hp : p.val ∉ T)
      (hd' : modulus T ∣ modulus S),
      ZMod.unitsMap hd' (includeAt h p.val x) = 1 by
    revert hd
    rw [he]
    exact hh _ (fun q hq => h q (Finset.mem_of_mem_erase hq))
      (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
  intro T ht hts hp hd'
  letI : NeZero (modulus S) := ⟨(Finset.prod_pos fun i hi => (h i hi).pos).ne'⟩
  let u := includeAt h p.val x
  let n := (u : ZMod (modulus S)).val
  have hn : (u : ZMod (modulus S)) = n := (ZMod.natCast_zmod_val _).symm
  have hn' : (ZMod.unitsMap hd' u : ZMod (modulus T)) = n := by
    rw [ZMod.unitsMap_val, hn, ZMod.cast_natCast hd']
  apply (split ht).injective
  rw [map_one]
  funext q
  apply Units.ext
  rw [split_nat ht _ n hn']
  have hnq : q.val ≠ p.val := fun hq => hp (hq ▸ q.property)
  have heq := split_nat h u n hn ⟨q.val, hts q.property⟩
  rw [show u = includeAt h p.val x from rfl, other h _ x _ hnq] at heq
  exact heq.symm

abbrev Word := ∀ p : ℕ, AddChar (Additive (ZMod p)ˣ) ℂ

noncomputable def value (h : Primes S) (z : Word) : (ZMod (modulus S))ˣ →* ℂ where
  toFun u := ∏ p : S, z p.val (Additive.ofMul (split h u p))
  map_one' := by simp
  map_mul' u v := by
    rw [map_mul, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    exact (z p.val).map_add_eq_mul (Additive.ofMul (split h u p)) (Additive.ofMul (split h v p))

noncomputable def character (h : Primes S) (z : Word) : DirichletCharacter ℂ (modulus S) :=
  MulChar.ofUnitHom (value h z).toHomUnits

theorem unit_value (h : Primes S) (z : Word) (u : (ZMod (modulus S))ˣ) :
    character h z u = ∏ p : S, z p.val (Additive.ofMul (split h u p)) := by
  change character h z u = value h z u
  simp [character]

theorem primitive (h : Primes S) (z : Word) (hz : ∀ p ∈ S, z p ≠ 1) :
    (character h z).IsPrimitive := by
  letI : NeZero (modulus S) :=
    ⟨(Finset.prod_pos fun i hi => (h i hi).pos).ne'⟩
  apply PrimitiveSupport.isPrimitive_of_prime_kernel_witnesses
  intro p hp hd
  have hm := mem_of_dvd h hp hd
  have hne : ∃ x : (ZMod p)ˣ, z p (Additive.ofMul x) ≠ 1 := by
    by_contra! hno
    exact hz p hm (DFunLike.ext _ _ fun x => hno x.toMul)
  obtain ⟨x,hx⟩ := hne
  refine ⟨includeAt h p x, drop h ⟨p,hm⟩ x _, ?_⟩
  rw [unit_value, Finset.prod_eq_single (⟨p,hm⟩ : S)]
  · rw [same h ⟨p,hm⟩ x]
    exact hx
  · intro q _ hq
    have hn : q.val ≠ p := fun e => hq (Subtype.ext e)
    rw [other h _ _ q hn]
    exact (z q.val).map_zero_eq_one
  · simp

end BPSW.PrimitiveCrt

#check @BPSW.PrimitiveCrt.mem_of_dvd
#check @BPSW.PrimitiveCrt.drop
#check @BPSW.PrimitiveCrt.unit_value
#check @BPSW.PrimitiveCrt.primitive
#print axioms BPSW.PrimitiveCrt.mem_of_dvd
#print axioms BPSW.PrimitiveCrt.drop
#print axioms BPSW.PrimitiveCrt.unit_value
#print axioms BPSW.PrimitiveCrt.primitive
