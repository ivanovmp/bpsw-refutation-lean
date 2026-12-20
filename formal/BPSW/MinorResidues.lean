import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators Classical

namespace BPSW.MinorResidues

theorem dvd_iff (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) (x y : ℤ) :
    ((↑(∏ p ∈ T, p):ℤ) ∣ x-y) ↔ ∀ p ∈ T, (x:ZMod p) = (y:ZMod p) := by
  constructor
  · intro hd p hp
    have hp' : (p:ℤ) ∣ x-y :=
      (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun q => q) hp)).trans hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) p).mpr hp'
    simpa only [Int.cast_sub, sub_eq_zero] using hz
  · intro hz
    apply Int.natCast_dvd.mpr
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ht p hp) (ht q hq)).mpr hne)
    · intro p hp
      apply Int.natCast_dvd.mp
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      rw [Int.cast_sub, hz p hp, sub_self]

private def reduce (T : Finset ℕ) : Fin (∏ p ∈ T, p) → ((p : ↥T) → ZMod p.val) :=
  fun i p => (i.val : ZMod p.val)

private theorem reduce_injective (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    Function.Injective (reduce T) := by
  intro i j he
  have hd : (↑(∏ p ∈ T, p):ℤ) ∣ (i.val:ℤ)-j.val := by
    apply (dvd_iff T ht _ _).mpr
    intro p hp
    simpa only [reduce, Int.cast_natCast] using congrFun he ⟨p,hp⟩
  by_contra hn
  have hnZ : (i.val:ℤ)-j.val ≠ 0 := by
    intro hz
    apply hn
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp hz)
  have ha := Nat.le_of_dvd (Int.natAbs_pos.mpr hnZ) (Int.natCast_dvd.mp hd)
  have hi := i.isLt
  have hj := j.isLt
  have hb : |(i.val:ℤ)-j.val| < (↑(∏ p ∈ T, p):ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  apply (not_lt_of_ge ha)
  apply Int.ofNat_lt.mp
  rwa [Int.natCast_natAbs]

private theorem reduce_bijective (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    Function.Bijective (reduce T) := by
  letI : ∀ p : ↥T, NeZero p.val := fun p => ⟨(ht p.val p.property).ne_zero⟩
  apply (Fintype.bijective_iff_injective_and_card (reduce T)).mpr
  refine ⟨reduce_injective T ht, ?_⟩
  rw [Fintype.card_fin, Fintype.card_pi]
  simp only [ZMod.card]
  exact (Finset.prod_coe_sort T (fun p : ℕ => p)).symm

noncomputable def e (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    Fin (∏ p ∈ T, p) ≃ ((p : ↥T) → ZMod p.val) :=
  Equiv.ofBijective (reduce T) (reduce_bijective T ht)

@[simp] theorem e_apply (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime)
    (i : Fin (∏ p ∈ T, p)) (p : ↥T) : e T ht i p = (i.val : ZMod p.val) :=
  rfl

theorem surjective (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    Function.Surjective (fun (x : ℤ) (p : ↥T) => (x : ZMod p.val)) := by
  intro a
  obtain ⟨i, hi⟩ := (e T ht).surjective a
  refine ⟨(i.val:ℤ), ?_⟩
  funext p
  simpa only [e_apply, Int.cast_natCast] using congrFun hi p

end BPSW.MinorResidues

#check @BPSW.MinorResidues.dvd_iff
#check @BPSW.MinorResidues.e
#check @BPSW.MinorResidues.e_apply
#check @BPSW.MinorResidues.surjective
#print axioms BPSW.MinorResidues.dvd_iff
#print axioms BPSW.MinorResidues.e_apply
#print axioms BPSW.MinorResidues.surjective
