import BPSW.SieveEnvelope

set_option Elab.async false
set_option maxHeartbeats 550000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveRadical BPSW.SieveEnvelope

namespace BPSW.SieveReach

variable {Q S W : Finset ℕ} {D n Z r : ℕ}

theorem one_le (hp : Primes W) : 1 ≤ (modulus W : ℝ) * g W := by
  rw [modulus,Nat.cast_prod,g,← Finset.prod_mul_distrib]
  refine Finset.one_le_prod ?_
  intro p h
  have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  rw [density,← mul_div_assoc]
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

theorem charge (hQ : Primes Q) (hW : Primes W) (hs : Q ⊆ S)
    (h : n ∣ D * modulus Q * modulus W) (hz : modulus W ≤ Z) :
    1 ≤ (Z:ℝ) * cost D n S := by
  have hu := missing hQ hW hs h
  have hdiv : modulus (required D n \ S) ∣ modulus W :=
    Finset.prod_dvd_prod_of_subset _ _ _ hu
  have hl := (Nat.le_of_dvd (Finset.prod_pos fun i hi => (hW i hi).pos) hdiv).trans hz
  exact (one_le (fun p hp => hW p (hu hp))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (pos D n S))

theorem lift_charge (hQ : Primes Q) (hs : Q ⊆ S) (hr : r ∈ Q)
    (h : n ∣ D * modulus Q * r) : cost D n S = 1 := by
  have hh := missing hQ (show Primes {r} by simpa [Primes] using hQ r hr)
    hs (D := D) (n := n) (by simpa [modulus] using h)
  have he : required D n \ S = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    have hpr : p = r := Finset.mem_singleton.mp (hh hp)
    exact (Finset.mem_sdiff.mp hp).2 (hpr ▸ hs hr)
  simp [cost,g,he]

/-- The subproduct R∩S alone accounts for the required price.
All other terms may be retained when taking the expectation. -/
theorem dominate (D n : ℕ) (S : Finset ℕ) :
    cost D n S ≤ SieveRisk.cost (required D n).powerset modulus
      (fun W => g (required D n \ W)) S := by
  let R := required D n
  have hm : R ∩ S ∈ R.powerset := Finset.mem_powerset.mpr Finset.inter_subset_left
  have hd : modulus (R ∩ S) ∣ modulus S :=
    Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
  have he : R \ (R ∩ S) = R \ S := by ext; simp
  have hnn (W : Finset ℕ) (_ : W ∈ R.powerset) :
      0 ≤ if modulus W ∣ modulus S then g (R \ W) else 0 := by
    split
    · exact pos D n W
    · exact le_rfl
  have hh := Finset.single_le_sum hnn hm
  rw [if_pos hd,he] at hh
  exact hh

theorem mean_eq (R : Finset ℕ) :
    SieveRisk.mean R.powerset modulus (fun W => g (R \ W)) =
      ∏ p ∈ R, (density p + (p:ℝ)^(-89/100:ℝ)) := by
  simp_rw [add_comm (density _)]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [modulus,Nat.cast_prod,Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
  rfl

end BPSW.SieveReach

#check @BPSW.SieveReach.one_le
#check @BPSW.SieveReach.charge
#check @BPSW.SieveReach.lift_charge
#check @BPSW.SieveReach.dominate
#check @BPSW.SieveReach.mean_eq
#print axioms BPSW.SieveReach.one_le
#print axioms BPSW.SieveReach.charge
#print axioms BPSW.SieveReach.lift_charge
#print axioms BPSW.SieveReach.dominate
#print axioms BPSW.SieveReach.mean_eq
