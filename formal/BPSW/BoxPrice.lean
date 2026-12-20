import BPSW.ScoreError
import BPSW.ShortTruncate

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError

namespace BPSW.BoxPrice

noncomputable def fee (a : ℕ) (V : Finset ℕ) := ∏ p ∈ V, (a:ℝ)/p
noncomputable def C := (4:ℝ)^16
noncomputable def top (z : ℕ) := 2 * (1 + 48 * Real.log z)

variable {S V : Finset ℕ} {a z f : ℕ}

theorem pos (a : ℕ) (V : Finset ℕ) : 0 ≤ fee a V :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem shift (V : Finset ℕ) : fee 4 V * (2:ℝ)^V.card = fee 8 V := by
  rw [fee,fee,← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by push_cast; ring

theorem total (hp : Primes S) (hz : 1 < z) (hs : ∀ p ∈ S, p ≤ z) (a : ℕ) :
    (∑ V ∈ S.powerset, fee a V) ≤ top z ^ a := by
  simp only [fee,← Finset.prod_one_add]
  refine le_trans ?_ (pow_le_pow_left₀ (ShortLogMoment.pos S)
    (ShortTruncate.mertens hz hp hs) a)
  rw [ShortLogMoment.mass,← Finset.prod_pow]
  refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
  simpa only [← mul_div_assoc,mul_one] using
    (one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(p:ℝ) by
      exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) a)

theorem weight (hp : Primes V) :
    (2:ℝ)^V.card / (modulus V).totient ≤ fee 4 V := by
  rw [ScoreClass.tot hp,Nat.cast_prod,← Finset.prod_const,← Finset.prod_div_distrib]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun p h => ?_
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
  rw [Nat.totient_prime (hp p h),Nat.cast_sub (hp p h).pos,Nat.cast_one,Nat.cast_ofNat,
    div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem root (hp : Primes V) :
    fee 4 V ≤ C / Real.sqrt (modulus V) := by
  have hm : 0 < modulus V := Finset.prod_pos fun p h => (hp p h).pos
  have he : (V.filter fun p => p < 16).card ≤ 16 := by
    refine le_trans (Finset.card_le_card (t := Finset.range 16) ?_) (Finset.card_range _).le
    exact fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) he)
  rw [← Finset.prod_const,Finset.prod_filter,fee,modulus,Nat.cast_prod,
    Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => by positivity) fun p h => ?_
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hp p h).one_le
  have h0 : (0:ℝ) < p := by linarith
  have hh : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt h1
  rw [Nat.cast_ofNat,div_mul_eq_mul_div,div_le_iff₀ h0]
  have hs := Real.sq_sqrt h0.le
  split
  · nlinarith
  rename_i h
  have h4 : 4 ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) h0.le).mpr
    (by norm_num; exact_mod_cast (le_of_not_gt h))
  nlinarith

end BPSW.BoxPrice

#check @BPSW.BoxPrice.pos
#check @BPSW.BoxPrice.shift
#check @BPSW.BoxPrice.total
#check @BPSW.BoxPrice.weight
#check @BPSW.BoxPrice.root
#print axioms BPSW.BoxPrice.pos
#print axioms BPSW.BoxPrice.shift
#print axioms BPSW.BoxPrice.total
#print axioms BPSW.BoxPrice.weight
#print axioms BPSW.BoxPrice.root
