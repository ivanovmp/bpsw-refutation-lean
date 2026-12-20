import BPSW.PaidBlock
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Exponent

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidBlock

namespace BPSW.PaidExponent

variable {a b d X E p e : ℕ} {S : Finset ℕ}

def Kills (d E : ℕ) : Prop := ∃ u : ℕ, Odd u ∧ ∀ x : ℕ, x.Coprime d → x^(E*u) ≡ 1 [MOD d]

theorem mul (ha : Kills a E) (hb : Kills b E) (hc : a.Coprime b) : Kills (a*b) E := by
  obtain ⟨u,hu,ha⟩ := ha
  obtain ⟨v,hv,hb⟩ := hb
  refine ⟨u*v,hu.mul hv,fun x hx => (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ?_⟩
  obtain ⟨hx,hy⟩ := Nat.coprime_mul_iff_right.mp hx
  constructor
  · rw [← mul_assoc,pow_mul]
    simpa only [one_pow] using (ha x hx).pow v
  · rw [mul_comm u v,← mul_assoc,pow_mul]
    simpa only [one_pow] using (hb x hy).pow u

theorem totient {u : ℕ} (hu : Odd u) (h : Nat.totient d ∣ E*u) : Kills d E := by
  obtain ⟨k,hk⟩ := h
  refine ⟨u,hu,fun x hx => ?_⟩
  rw [hk,pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient hx).pow k

theorem prime (hp : p.Prime) (ho : Odd p) (h : 2^(p-1).factorization 2 ∣ E) :
    Kills (p^e) E := by
  rcases Nat.eq_zero_or_pos e with rfl|he
  · exact ⟨1,by decide,by simp [Nat.ModEq,Nat.mod_one]⟩
  have hn := Nat.sub_pos_of_lt hp.one_lt
  have ht : Odd (ordCompl[2] (p-1)) := Nat.odd_iff.mpr (by
    have hh := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    omega)
  apply totient ((show Odd (p^(e-1)) from ho.pow).mul ht)
  rw [Nat.totient_prime_pow hp he]
  have hh := Nat.ordProj_mul_ordCompl_eq_self (p-1) 2
  calc
    _ = 2^(p-1).factorization 2 * (p^(e-1)*ordCompl[2] (p-1)) := by
      rw [mul_left_comm (2^_),hh]
    _ ∣ _ := mul_dvd_mul h dvd_rfl

theorem supported (X : ℕ) (hs : Primes S) (ho : 2 ∉ S)
    (h : ∀ p ∈ S, 2^(p-1).factorization 2 ∣ E) : Kills (block X S) E := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp [block,Nat.ModEq,Nat.mod_one]⟩
  | @insert p S hp ih =>
    have hm := Finset.mem_insert_self p S
    have hu := hs p hm
    have hn : Odd p := Nat.odd_iff.mpr (hu.eq_two_or_odd.resolve_left (by rintro rfl; contradiction))
    have hS : Primes S := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [block,Finset.prod_insert hp]
    exact mul (prime hu hn (h p hm)) (ih hS
      (fun hh => ho (Finset.mem_insert_of_mem hh)) (fun q hq => h q (Finset.mem_insert_of_mem hq)))
      ((PaidBlock.coprime hS hu hp X).pow_left _)

theorem exponent [NeZero d] (hE : 0 < E) (h : Kills d E) :
    2^(Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ E := by
  obtain ⟨u,hu,h⟩ := h
  have hp : u ≠ 0 := by obtain ⟨k,hk⟩ := hu; omega
  have hd : Monoid.exponent (ZMod d)ˣ ∣ E*u := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    have he := (ZMod.natCast_eq_natCast_iff _ _ d).mpr (h _ (ZMod.val_coe_unit_coprime x))
    rw [Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_one] at he
    exact Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_one]; exact he)
  have he : Monoid.exponent (ZMod d)ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hh := ((Nat.factorization_le_iff_dvd he (mul_ne_zero hE.ne' hp)).mpr hd) 2
  rw [Nat.factorization_mul hE.ne' hp,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
    (by have := Nat.odd_iff.mp hu; omega : ¬2 ∣ u),add_zero] at hh
  exact (pow_dvd_pow 2 hh).trans (Nat.ordProj_dvd E 2)

end BPSW.PaidExponent

#check @BPSW.PaidExponent.mul
#check @BPSW.PaidExponent.totient
#check @BPSW.PaidExponent.prime
#check @BPSW.PaidExponent.supported
#check @BPSW.PaidExponent.exponent
#print axioms BPSW.PaidExponent.mul
#print axioms BPSW.PaidExponent.totient
#print axioms BPSW.PaidExponent.prime
#print axioms BPSW.PaidExponent.supported
#print axioms BPSW.PaidExponent.exponent
