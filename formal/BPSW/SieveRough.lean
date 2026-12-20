import BPSW.SieveSplit
import BPSW.CutExperiment

set_option Elab.async false
set_option maxHeartbeats 440000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.MixIncidence

namespace BPSW.SieveRough

variable {z a p X Y B : ℕ} {T : Finset ℕ}

def factors (T : Finset ℕ) (z a : ℕ) :=
  if a ∈ T then (a^2-1).primeFactors.filter (fun p => z < p) else ∅

theorem mem (h : p ∈ factors T z a) :
    a ∈ T ∧ p.Prime ∧ p ∣ a^2-1 ∧ z < p := by
  by_cases ha : a ∈ T
  · rw [factors,if_pos ha] at h
    obtain ⟨hp,hz⟩ := Finset.mem_filter.mp h
    exact ⟨ha,(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1,hz⟩
  · simp [factors,ha] at h

theorem prime (T : Finset ℕ) (z a : ℕ) : Primes (factors T z a) :=
  fun _ hp => (mem hp).2.1

abbrev R (T : Finset ℕ) (z a : ℕ) := modulus (factors T z a)

theorem eq (ha : a ∈ T) : R T z a = SieveSplit.rough (a^2-1) z := by
  unfold R modulus SieveSplit.rough
  rw [factors,if_pos ha]

theorem nonzero (T : Finset ℕ) (z a : ℕ) : NeZero (R T z a) :=
  ⟨(MasterLaw.squarefree (prime T z a)).ne_zero⟩

theorem bounded (z : ℕ) (hY : 0 < Y) (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) (a : ℕ) :
    R T z a ≤ Y^2 := by
  by_cases ha : a ∈ T
  · have hd : R T z a ∣ a^2-1 := by
      rw [eq ha]
      exact (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _)
    have hh := hT a ha
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ hh.1 (by decide : 2 ≠ 0))) hd).trans
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hh.2 _))
  · simpa only [R,modulus,factors,if_neg ha,Finset.prod_empty] using (Nat.one_le_pow 2 Y hY)

theorem data (hY : 0 < Y) (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) (hz : 1 < z) (hb : Y^2 ≤ z^B) :
    Data T (factors T z) Y B := by
  refine ⟨fun a _ => prime T z a,fun a ha => (hT a ha).2,fun a _ => bounded z hY hT a,?_,?_⟩
  · intro a _
    have hh := Finset.pow_card_le_prod (factors T z a) (fun p => p) z
      (fun p hp => (mem hp).2.2.2.le)
    exact (Nat.pow_le_pow_iff_right hz).mp (hh.trans ((bounded z hY hT a).trans hb))
  · intro a ha p hp
    have hu := mem hp
    letI : Fact p.Prime := ⟨hu.2.1⟩
    have he := (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 a (hT a ha).1.le)).mpr hu.2.2.1
    apply sq_eq_one_iff.mp
    simpa only [Nat.cast_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he.symm

theorem rough (h : Data T (factors T z) Y B) (a : ℕ) (ha : a ∈ T) :
    Squarefree (R T z a) ∧ (R T z a).primeFactors.card ≤ B ∧ R T z a ≤ Y^2 := by
  have he : (R T z a).primeFactors = factors T z a := Nat.primeFactors_prod (prime T z a)
  exact ⟨MasterLaw.squarefree (prime T z a),he.symm ▸ h.count a ha,h.prod a ha⟩

noncomputable def rep (T : Finset ℕ) (z a i : ℕ) : (ZMod (R T z a))ˣ :=
  if h : i.Coprime (R T z a) then ZMod.unitOfCoprime i h else 1

theorem lift (T : Finset ℕ) (a : ℕ) {i : ℕ} (hi : i.Prime) (hz : i ≤ z) :
    (rep T z a i : ZMod (R T z a)) = i := by
  have hc : i.Coprime (R T z a) := by
    refine MasterLaw.coprime_product (prime T z a) hi (fun hin => ?_)
    exact (not_lt.mpr hz) (mem hin).2.2.2
  rw [rep,dif_pos hc,ZMod.coe_unitOfCoprime]

end BPSW.SieveRough

#check @BPSW.SieveRough.mem
#check @BPSW.SieveRough.prime
#check @BPSW.SieveRough.eq
#check @BPSW.SieveRough.nonzero
#check @BPSW.SieveRough.bounded
#check @BPSW.SieveRough.data
#check @BPSW.SieveRough.rough
#check @BPSW.SieveRough.lift
#print axioms BPSW.SieveRough.mem
#print axioms BPSW.SieveRough.prime
#print axioms BPSW.SieveRough.eq
#print axioms BPSW.SieveRough.nonzero
#print axioms BPSW.SieveRough.bounded
#print axioms BPSW.SieveRough.data
#print axioms BPSW.SieveRough.rough
#print axioms BPSW.SieveRough.lift
