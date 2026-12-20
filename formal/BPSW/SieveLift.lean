import BPSW.HitSieve
import Mathlib.Data.Nat.Factorization.Basic

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open BPSW.NegFifteenFullNeighbours

namespace BPSW.SieveLift

variable {a b d p : ℕ}

def safe (d b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → ¬ b^2 ≡ 1 [MOD p^(d.factorization p+1)]

private theorem at_two (hd : 0 < d) (h8 : 8 ∣ d) (hb : b % 8 = 5) :
    ¬ b^2 ≡ 1 [MOD 2^(d.factorization 2+1)] := by
  have hh : 3 ≤ d.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp h8
  intro he
  have h16 : b^2 ≡ 1 [MOD 16] := he.of_dvd (pow_dvd_pow 2 (show 4 ≤ d.factorization 2+1 by omega))
  have hr : b ≡ 5 [MOD 16] ∨ b ≡ 13 [MOD 16] := by
    unfold Nat.ModEq
    omega
  rcases hr with h | h
  · exact (by decide : ¬ (5:ℕ)^2 ≡ 1 [MOD 16]) ((h.symm.pow 2).trans h16)
  · exact (by decide : ¬ (13:ℕ)^2 ≡ 1 [MOD 16]) ((h.symm.pow 2).trans h16)

private theorem next_dvd (p d : ℕ) :
    p^(d.factorization p+1) ∣ d*p := by
  rw [pow_succ]
  exact mul_dvd_mul (Nat.ordProj_dvd d p) dvd_rfl

private theorem perturb (hd : 0 < d) (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ d)
    {m : ℕ} (hm : ¬p ∣ m) (hb : b^2 ≡ 1 [MOD p^(d.factorization p+1)]) :
    ¬ (b+d*m)^2 ≡ 1 [MOD p^(d.factorization p+1)] := by
  have hn : ¬ p ∣ b := by
    intro hh
    have hu := hb.of_dvd (dvd_pow_self p (Nat.succ_ne_zero (d.factorization p)))
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hu.symm.trans
      (dvd_pow (by exact hh) (by decide : 2 ≠ 0)).modEq_zero_nat))
  have hh : ¬ p ∣ m * (2*b+d*m) := by
    intro hu
    have he := (hp.dvd_mul.mp hu).resolve_left hm
    have hh' := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h m)).mpr he
    exact hn ((hp.dvd_mul.mp hh').resolve_left
      (fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)))
  intro he
  rw [show (b+d*m)^2 = b^2 + d*(m*(2*b+d*m)) by ring] at he
  have hs : p^(d.factorization p+1) ∣ d*(m*(2*b+d*m)) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel' (b^2)
    rw [add_zero]
    exact he.trans hb.symm
  have hc := (hp.coprime_iff_not_dvd.mpr hh).pow_left (d.factorization p+1)
  exact Nat.pow_succ_factorization_not_dvd hd.ne' hp (hc.dvd_of_dvd_mul_right hs)

/-- Shift by a single multiple of d. The multiplier vanishes at every
prime at which the original lift already avoids the extra power. -/
theorem exists_safe (hd : 0 < d) (h8 : 8 ∣ d) (hb : b % 8 = 5) :
    ∃ c : ℕ, c ≡ b [MOD d] ∧ safe d c := by
  let S := d.primeFactors.filter fun p => ¬ b^2 ≡ 1 [MOD p^(d.factorization p+1)]
  let m := ∏ p ∈ S, p
  have he : b+d*m ≡ b [MOD d] := by
    simpa only [add_zero] using (dvd_mul_right d m).modEq_zero_nat.add_left b
  refine ⟨b+d*m,he,?_⟩
  intro p hp h
  by_cases hp2 : p = 2
  · subst p
    exact at_two hd h8 ((he.of_dvd h8).trans (show b ≡ 5 [MOD 8] from hb))
  by_cases hs : b^2 ≡ 1 [MOD p^(d.factorization p+1)]
  · apply perturb hd hp hp2 h _ hs
    intro hm
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hm
    obtain ⟨hqd,hqn⟩ := Finset.mem_filter.mp hq
    have hh := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hqd).1).mp hpq
    exact hqn (hh ▸ hs)
  · have hm : p ∣ m := Finset.dvd_prod_of_mem (fun p : ℕ => p)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne'⟩,hs⟩)
    have hu := (next_dvd p d).trans (mul_dvd_mul (dvd_refl d) hm)
    have hc : b+d*m ≡ b [MOD p^(d.factorization p+1)] := by
      simpa only [add_zero] using hu.modEq_zero_nat.add_left b
    exact fun hbad => hs ((hc.symm.pow 2).trans hbad)

theorem valuation (hs : safe d b) (ha : a ≡ b [MOD d^2]) (hp : p.Prime) (h : p ∣ d) :
    (a^2-1).factorization p ≤ d.factorization p := by
  by_cases hz : a^2-1 = 0
  · simp [hz]
  by_contra! hlt
  have he := (hp.pow_dvd_iff_le_factorization hz).mpr (Nat.succ_le_of_lt hlt)
  have hh : 1 ≡ a^2 [MOD p^(d.factorization p+1)] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ a^2)).mpr he
  have hd : p^(d.factorization p+1) ∣ d^2 := by
    rw [sq]
    exact (next_dvd p d).trans (mul_dvd_mul dvd_rfl h)
  exact hs p hp h (((ha.of_dvd hd).symm.pow 2).trans hh.symm)

end BPSW.SieveLift

#check @BPSW.SieveLift.exists_safe
#check @BPSW.SieveLift.valuation
#print axioms BPSW.SieveLift.exists_safe
#print axioms BPSW.SieveLift.valuation
