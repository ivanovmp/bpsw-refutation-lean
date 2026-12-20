import BPSW.SievePaid
import BPSW.HitExponent

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.OldOddPower

namespace BPSW.SieveCoset

variable {Q A E a p : ℕ}

/-- A residue in the translate of a subgroup of E-th powers. -/
def meets (a : ℕ) (H : Subgroup (ZMod Q)ˣ) (x : (ZMod Q)ˣ) (A : ℕ) : Prop :=
  ∃ y ∈ H, (a : ZMod Q) * (↑(x ^ A * y) : ZMod Q) + 1 = 0

def powers (H : Subgroup (ZMod Q)ˣ) (E : ℕ) :=
  ∀ y ∈ H, ∃ z : (ZMod Q)ˣ, z ^ E = y

theorem odd_power {S : Finset ℕ} (hS : Primes S) (hE : 0 < E)
    (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    {H : Subgroup (ZMod (modulus S))ˣ} (hc : powers H E)
    {x : (ZMod (modulus S))ˣ} (hA : E ∣ A) (ha : meets a H x A) :
    ∃ n : ℕ, Odd n ∧ modulus S ∣ a^n + 1 := by
  obtain ⟨y,hy,h⟩ := ha
  obtain ⟨z,rfl⟩ := hc y hy
  obtain ⟨m,rfl⟩ := hA
  rw [Nat.mul_comm E m,pow_mul,← mul_pow] at h
  obtain ⟨n,ho,hn⟩ := exists_odd_power_of_exponent (HitExponent.label S hS E hE ht)
    (x^m * z)
  have he := congrArg (fun u : ZMod (modulus S) => u ^ n) (eq_neg_of_add_eq_zero_left h)
  have hf := congrArg (Units.coeHom (ZMod (modulus S))) hn
  rw [map_pow,map_one] at hf
  change (↑((x^m*z)^E) : ZMod (modulus S))^n = 1 at hf
  rw [mul_pow,hf,mul_one,ho.neg_one_pow] at he
  refine ⟨n,ho,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,he,neg_add_cancel]

theorem exclude (hp : 2 < p) (hq : p ∣ Q) (ha : 1 ≤ a)
    (hn : ∃ n : ℕ, Odd n ∧ Q ∣ a^n + 1) : ¬ p ∣ a-1 := by
  obtain ⟨n,_,hd⟩ := hn
  intro hh
  have he := (Nat.modEq_iff_dvd' ha).mpr hh
  have hu := ((he.pow n).add_right 1).trans (hq.trans hd).modEq_zero_nat
  rw [one_pow] at hu
  exact (not_le.mpr hp) (Nat.le_of_dvd (by decide : 0 < 1+1) (Nat.modEq_zero_iff_dvd.mp hu))

theorem shared (hp : p.Prime) (hp2 : 2 < p) (hq : p ∣ Q) (ha : 1 ≤ a)
    (hn : ∃ n : ℕ, Odd n ∧ Q ∣ a^n + 1)
    (hs : ¬ p^2 ∣ a+1) (hd : p ∣ a^2-1) :
    p ∣ a+1 ∧ ¬ p^2 ∣ a^2-1 := by
  have he : a^2-1 = (a-1)*(a+1) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_sub_cancel_left]
    ring
  rw [he] at hd ⊢
  have hh := exclude hp2 hq ha hn
  exact ⟨(hp.dvd_mul.mp hd).resolve_left hh, fun hbad =>
    hs (((hp.coprime_iff_not_dvd.mpr hh).pow_left 2).dvd_of_dvd_mul_left hbad)⟩

end BPSW.SieveCoset

#check @BPSW.SieveCoset.odd_power
#check @BPSW.SieveCoset.exclude
#check @BPSW.SieveCoset.shared
#print axioms BPSW.SieveCoset.odd_power
#print axioms BPSW.SieveCoset.exclude
#print axioms BPSW.SieveCoset.shared
