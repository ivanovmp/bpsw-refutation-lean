import BPSW.SieveCoset
import BPSW.SieveSplit

set_option Elab.async false
set_option maxHeartbeats 550000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCoset BPSW.SievePaid BPSW.SieveLift
open BPSW.NegFifteenClass BPSW.NegFifteenFullNeighbours BPSW.OldProjection
open BPSW.OldPowerImage

namespace BPSW.SieveClass

variable {S : Finset ℕ} {a b d Q A E z t : ℕ} {W : Finset ℕ}

/-- The simultaneous sieve conditions imposed on a tag a. -/
structure Allowed (a b d z A : ℕ) (H : Subgroup (ZMod Q)ˣ) (x : (ZMod Q)ˣ) : Prop where
  prime : a.Prime
  paid : a ≡ b [MOD d^2]
  high : meets a H x A
  lift : ∀ p : ℕ, p.Prime → p ∣ Q → ¬ p^2 ∣ a+1
  sieve : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d → p ∣ a^2-1 → p ∣ Q

theorem project {K : Subgroup (ZMod Q)ˣ} {x : (ZMod Q)ˣ}
    (h : meets a (powerImage K E) x A) :
    ∃ w : (ZMod Q)ˣ, (a : ZMod Q) * (w : ZMod Q) + 1 = 0 ∧
      QuotientGroup.mk' (powerImage K E) w = (QuotientGroup.mk' (powerImage K E) x)^A := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨x^A*y,he,?_⟩
  have hh : QuotientGroup.mk' (powerImage K E) y = 1 :=
    (QuotientGroup.eq_one_iff y).mpr hy
  rw [map_mul,map_pow,hh,mul_one]

theorem factors (hS : Primes S) (hd : 0 < d) (hc : d.Coprime (modulus S))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ modulus S → 2 < p)
    (hE : 0 < E) (hdiv : E ∣ A) (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    {H : Subgroup (ZMod (modulus S))ˣ} {x : (ZMod (modulus S))ˣ} (hh : powers H E)
    (hb : safe d b) (ha : Allowed a b d z A H x)
    (hl : ∀ p : ℕ, p.Prime → z < p → ¬ p^2 ∣ a^2-1) :
    ∃ m j : ℕ, a^2-1 = m * j * SieveSplit.rough (a^2-1) z ∧ m.Coprime j ∧
      (m*j).Coprime (SieveSplit.rough (a^2-1) z) ∧ m ∣ d ∧ j ∣ modulus S ∧ j ∣ a+1 := by
  have hn := odd_power hS hE ht hh hdiv ha.high
  have hq : 0 < modulus S := Finset.prod_pos fun p hp => (hS p hp).pos
  have hpos : 0 < a^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ ha.prime.one_lt (by decide : 2 ≠ 0))
  refine SieveSplit.split _ _ _ _ _ hpos hd hq hc ?_ (fun p hp _ hz => hl p hp hz)
  intro p hp hpn hsmall
  by_cases h : p ∣ d
  · exact Or.inl ⟨h,valuation hb ha.paid hp h⟩
  · have hq' := ha.sieve p hp hsmall h hpn
    exact Or.inr ⟨hq',shared hp (hodd p hp hq') hq' ha.prime.one_le hn (ha.lift p hp hq') hpn⟩

theorem eligible (hS : Primes S) (hd : 0 < d) (hd' : small ∣ d) (hc : d.Coprime (modulus S))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ modulus S → 2 < p)
    (hE : 0 < E) (hdiv : E ∣ A) (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    {K : Subgroup (ZMod (modulus S))ˣ} (g : oldGroup (ZMod d)ˣ K E)
    {x : (ZMod (modulus S))ˣ} (hx : QuotientGroup.mk' (powerImage K E) x = g.2)
    (hb : safe d b) (hres : Residues b)
    (he : (b : ZMod d) * (↑(g.1 ^ A) : ZMod d) = t)
    (ha : Allowed a b d z A (powerImage K E) x) (hout : a ∉ W) (h13 : 13 < a)
    (hl : ∀ p : ℕ, p.Prime → z < p → ¬ p^2 ∣ a^2-1) :
    Eligible W t a (SieveSplit.rough (a^2-1) z) K E (g^A) := by
  have hh : powers (powerImage K E) E := by
    intro y hy
    obtain ⟨w,_,hw⟩ := (mem_powerImage_iff K E y).mp hy
    exact ⟨w,hw⟩
  have h : a ≡ b [MOD d] := ha.paid.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  refine ⟨hout,⟨ha.prime,h13,residues hres (h.of_dvd hd')⟩,?_,?_,
    factors hS hd hc hodd hE hdiv ht hh hb ha hl⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
    exact he
  · obtain ⟨w,hw,hy⟩ := project ha.high
    rw [hx] at hy
    exact ⟨w,hw,hy⟩

end BPSW.SieveClass

#check @BPSW.SieveClass.project
#check @BPSW.SieveClass.factors
#check @BPSW.SieveClass.eligible
#print axioms BPSW.SieveClass.project
#print axioms BPSW.SieveClass.factors
#print axioms BPSW.SieveClass.eligible
