import BPSW.MassRough
import BPSW.PrimeSift

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortSieve BPSW.ShortCount
open BPSW.PrimeModel BPSW.PrimeMask BPSW.PrimeSift BPSW.MassRough BPSW.ShortTail

namespace BPSW.MassClass


variable {m z r n a : ℕ}

noncomputable def V (z : ℕ) := model (mask 1 z) inv

def slice (n z m a : ℕ) := (rough n z).filter fun i => Nat.ModEq m i a

private theorem eq_count (ha : Nat.Coprime a m) :
    count (base n (2*n) m a) (fun _ => 1) Nat.primeFactors (mask m z) =
    ((slice n z m a).card:ℝ) := by
  rw [count,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext i
  simp only [base,slice,rough,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hi,hc⟩,hd⟩
    refine ⟨⟨hi,Finset.disjoint_left.mpr ?_⟩,hc⟩
    intro p hp h
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hp
    refine Finset.disjoint_left.mp hd (mem.mpr ⟨hp,(Finset.mem_Icc.mp hl).2,?_⟩) h
    intro hm
    have hu := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
    have hh := Nat.modEq_zero_iff_dvd.mp ((hc.of_dvd hm).symm.trans hu)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes ha hh hm)
  · rintro ⟨⟨hi,hd⟩,hc⟩
    refine ⟨⟨hi,hc⟩,hd.mono_left ?_⟩
    intro p hp
    obtain ⟨hp,hl,_⟩ := mem.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hl⟩,hp⟩

theorem bounds (hz : 1 ≤ z) (hm : 0 < m) (ha : Nat.Coprime a m)
    (hr : Even r) (he : fee r < 1) (n : ℕ) :
    n/(m:ℝ) * ((1-fee r) * model (mask m z) inv) - (z:ℝ)^(2*r+5) ≤
      ((slice n z m a).card:ℝ) ∧
    ((slice n z m a).card:ℝ) ≤
      n/(m:ℝ) * (model (mask m z) inv / (1-fee r)) + (z:ℝ)^(2*r+5) := by
  obtain ⟨s,h,herr⟩ := uniform z hz (mask m z) (prime m z) (fun _ hi => (mem.mp hi).2.1)
    r hr inv (fun _ hi => limits hi)
  have hg (p) (hp : p ∈ mask m z) : 0 ≤ inv p ∧ inv p ≤ 1 :=
    ⟨(limits hp).1,(limits hp).2.1.trans (by norm_num)⟩
  have hh : n ≤ 2*n := by omega
  have hs : scale n (2*n) m = n/(m:ℝ) := by
    unfold scale
    push_cast
    ring
  have hn : 0 ≤ scale n (2*n) m := by rw [hs]; positivity
  obtain ⟨hl,hu⟩ := estimate s h herr he hg hn (base n (2*n) m a)
    (fun _ => 1) (fun _ _ => zero_le_one) Nat.primeFactors
  let t : Pack (mask m z) (z^(2*r+4)*z) z :=
    ⟨lower s,∅,fun U hU => (Finset.mem_union.mp hU).elim (s.iu U) (s.ib U),
      by simp [inside],by simp,lower_level s hz,by simp [level]⟩
  have ht := PrimeSift.error a t hh hm
  have hb := PrimeSift.error a s hh hm
  rw [← eq_count ha,← hs]
  refine ⟨le_trans (sub_le_sub_left ?_ _) hl,hu.trans (add_le_add le_rfl ?_)⟩
  · simpa only [t,Nat.cast_mul,Nat.cast_pow,show 2*r+5 = 2*r+4+1 by omega,
      pow_succ (z:ℝ) (2*r+4)] using ht
  · rw [Nat.cast_pow] at hb
    exact hb.trans (pow_le_pow_right₀ (by exact_mod_cast hz) (by omega))

theorem plain (hz : 1 ≤ z) (hr : Even r) (he : fee r < 1) (n : ℕ) :
    n * ((1-fee r) * V z) - (z:ℝ)^(2*r+5) ≤ ((rough n z).card:ℝ) ∧
    ((rough n z).card:ℝ) ≤ n * (V z / (1-fee r)) + (z:ℝ)^(2*r+5) := by
  have hh : slice n z 1 1 = rough n z := by
    ext i
    simp [slice,Nat.ModEq,Nat.mod_one]
  simpa only [hh,Nat.cast_one,div_one,V] using
    bounds hz (by decide : 0 < 1) (by decide : Nat.Coprime 1 1) hr he n

end BPSW.MassClass

#check @BPSW.MassClass.bounds
#check @BPSW.MassClass.plain
#print axioms BPSW.MassClass.bounds
#print axioms BPSW.MassClass.plain
