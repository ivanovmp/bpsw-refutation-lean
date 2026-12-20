import BPSW.PoolEnergy
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PrimeTotient

theorem power {m : ℕ} (hm : IsPrimePow m) : m ≤ 2*m.totient := by
  obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff m).mp hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  calc
    _ ≤ p^k*(2*(p-1)) := Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
    _ = _ := by ac_rfl

private theorem coprime_modulus {F : Finset ℕ} {r : ℕ} (hf : Primes F)
    (hr : r.Prime) (hn : r ∉ F) : r.Coprime (modulus F) :=
  Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes hr (hf p hp)).mpr (fun he => hn (he.symm ▸ hp))

private theorem ratios {F : Finset ℕ} (hf : Primes F) :
    (2 : ℝ)^F.card / ((modulus F).totient : ℝ) = ∏ p ∈ F, 2/(p.totient : ℝ) := by
  induction F using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p F hpf ih =>
    have hp := hf p (Finset.mem_insert_self _ _)
    have hF : Primes F := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have hMod : modulus (insert p F) = p * modulus F := Finset.prod_insert hpf
    rw [Finset.card_insert_of_notMem hpf, pow_succ', hMod,
      Nat.totient_mul (coprime_modulus hF hp hpf), Nat.cast_mul, Finset.prod_insert hpf, ← ih hF,
      div_mul_div_comm]

private theorem inverse_totient {p : ℕ} (hp : p.Prime) :
    (1 : ℝ)/(p.totient : ℝ) ≤ 2/(p : ℝ) := by
  have ht : (0 : ℝ) < p.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  apply (div_le_div_iff₀ ht hp0).mpr
  rw [one_mul]
  exact_mod_cast power hp.isPrimePow

theorem factor {F : Finset ℕ} {r : ℕ} (hf : MasterCrt.Primes F) (hr : r.Prime) (hn : r ∉ F) :
    (2 : ℝ)^F.card / ((MasterCrt.modulus F * r).totient : ℝ) ≤
      2 * PoolEnergy.factor F * (1/(r : ℝ)) := by
  have hRatios : (2 : ℝ)^F.card / ((modulus F).totient : ℝ) ≤ PoolEnergy.factor F := by
    rw [ratios hf, PoolEnergy.factor]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
    have h := mul_le_mul_of_nonneg_left (inverse_totient (hf p hp)) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [← mul_div_assoc, mul_one, show (2 : ℝ)*2 = 4 by norm_num] using h
  have hFactor : 0 ≤ PoolEnergy.factor F := Finset.prod_nonneg fun p _ => by positivity
  rw [Nat.totient_mul (coprime_modulus hf hr hn).symm, Nat.cast_mul]
  calc
    _ = ((2 : ℝ)^F.card / ((modulus F).totient : ℝ)) * (1/(r.totient : ℝ)) := by
      rw [div_mul_div_comm, mul_one]
    _ ≤ PoolEnergy.factor F * (2/(r : ℝ)) :=
      mul_le_mul hRatios (inverse_totient hr) (by positivity) hFactor
    _ = _ := by ring

end BPSW.PrimeTotient

#check @BPSW.PrimeTotient.power
#check @BPSW.PrimeTotient.factor
#print axioms BPSW.PrimeTotient.power
#print axioms BPSW.PrimeTotient.factor
