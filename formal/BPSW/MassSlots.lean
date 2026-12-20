import BPSW.MassProgression

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.BoxDyadic BPSW.BoxWeight BPSW.MassClass BPSW.MassRough
open BPSW.MassProgression BPSW.MassBox BPSW.ShortTail

namespace BPSW.MassSlots


variable {s m z r : ℕ}

theorem sum_hits (s m n z : ℕ) :
    (∑ i ∈ rough n z, F s m i) =
      ∑ v : Slots (choices s m) (2*s), hits n z 120120 20021 (base v) := by
  unfold hits
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F,formula]
  by_cases h : i % 120120 = 20021
  · have hh : Nat.ModEq 120120 i 20021 := h
    simp only [if_pos h,hh,true_and]
  have hh : ¬ Nat.ModEq 120120 i 20021 := h
  simp [hh,h]

theorem bounds (hz : 120120 ≤ z) (hu : z ≤ 2^left s m) (hr : Even r)
    (he : fee r < 1) (n : ℕ) :
    n * center s m * ((1-fee r) * V z) - BoxPrime.mass s m * D s m * (z:ℝ)^(2*r+5)
      ≤ (∑ i ∈ rough n z, F s m i) ∧
    (∑ i ∈ rough n z, F s m i) ≤
      n * center s m * (V z / (1-fee r)) + BoxPrime.mass s m * D s m * (z:ℝ)^(2*r+5) := by
  let A := choices s m
  let k := 2*s
  have hc (v : Slots A k) : 0 < base v :=
    Finset.prod_pos fun i _ => (Finset.mem_filter.mp (v i).property).2.pos
  have hD (v : Slots A k) : base v ≤ D s m := by
    have hh : base v ≤ ∏ _i : Fin k, 2^right s m :=
      Finset.prod_le_prod' fun i _ =>
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (v i).property).1).2
    simpa [k,D,pow_mul] using hh
  have hd (v : Slots A k) (p : ℕ) (hp : p.Prime) (hl : p ≤ z) : ¬p ∣ base v := by
    intro hh
    obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (v i).val)).mp hh
    obtain ⟨hb,hp'⟩ := Finset.mem_filter.mp (v i).property
    rw [(Nat.prime_dvd_prime_iff_eq hp hp').mp hi] at hl
    exact (not_lt.mpr (hl.trans hu)) (Finset.mem_Ioc.mp hb).1
  have hh (v : Slots A k) :=
    MassProgression.bounds (by decide : 0 < 120120) hz
      (by decide : Nat.Coprime 20021 120120) (hd v) (hc v) hr he n
  have hcost (v : Slots A k) : (z:ℝ)^(2*r+5) ≤
      1/(base v:ℝ) * D s m * (z:ℝ)^(2*r+5) := by
    apply le_mul_of_one_le_left (by positivity)
    rw [one_div,inv_mul_eq_div,one_le_div (by exact_mod_cast hc v)]
    exact_mod_cast hD v
  have heq : n * center s m = n/(↑(Nat.totient 120120):ℝ) * BoxPrime.mass s m := by
    rw [MassBox.phi,center]; push_cast; ring
  rw [heq,sum_hits]
  unfold BoxPrime.mass mass
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum fun v _ => (sub_le_sub_left (hcost v) _).trans (hh v).1,
    Finset.sum_le_sum fun v _ => (hh v).2.trans (add_le_add le_rfl (hcost v))⟩

end BPSW.MassSlots

#check @BPSW.MassSlots.sum_hits
#check @BPSW.MassSlots.bounds
#print axioms BPSW.MassSlots.sum_hits
#print axioms BPSW.MassSlots.bounds
