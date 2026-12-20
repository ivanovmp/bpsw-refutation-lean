import BPSW.MassClass

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.ShortPair BPSW.PrimeModel BPSW.PrimeMask BPSW.MassClass
open BPSW.MassRough BPSW.ShortTail

namespace BPSW.MassProgression


variable {q d z r a : ℕ}

theorem convert (hq : 0 < q) (hz : q ≤ z)
    (hd : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d) :
    model (mask (q*d) z) inv * q.totient = q * V z := by
  have he : mask 1 z = mask (q*d) z ∪ q.primeFactors := by
    ext p
    rw [Finset.mem_union,mem,mem,Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp,hl,_⟩
      by_cases h : p ∣ q
      · exact Or.inr ⟨hp,h,hq.ne'⟩
      exact Or.inl ⟨hp,hl,fun hm => (hp.dvd_mul.mp hm).elim h (hd p hp hl)⟩
    · rintro (⟨hp,hl,_⟩|⟨hp,hu,_⟩)
      · exact ⟨hp,hl,hp.not_dvd_one⟩
      exact ⟨hp,(Nat.le_of_dvd hq hu).trans hz,hp.not_dvd_one⟩
  have hs : Disjoint (mask (q*d) z) q.primeFactors := Finset.disjoint_left.mpr
    fun _ h hh => (mem.mp h).2.2 (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hh) _)
  rw [totient,V,he,model,model,model,Finset.prod_union hs]
  ring

noncomputable def hits (n z q a d : ℕ) :=
  ∑ i ∈ rough n z, if Nat.ModEq q i a ∧ d ∣ i-1 then (1:ℝ) else 0

theorem bounds (hq : 0 < q) (hz : q ≤ z) (ha : Nat.Coprime a q)
    (hd : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d) (hd' : 0 < d)
    (hr : Even r) (he : fee r < 1) (n : ℕ) :
    n/(q.totient:ℝ) * (1/(d:ℝ)) * ((1-fee r) * V z) - (z:ℝ)^(2*r+5) ≤
      hits n z q a d ∧
    hits n z q a d ≤
      n/(q.totient:ℝ) * (1/(d:ℝ)) * (V z / (1-fee r)) + (z:ℝ)^(2*r+5) := by
  have hc : Nat.Coprime q d := by
    by_contra hf
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hf
    exact hd p hp ((Nat.le_of_dvd hq h1).trans hz) h2
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder hc a 1
  have hcop : Nat.Coprime b (q*d) :=
    Nat.Coprime.mul_right (hb.gcd_eq.trans ha) (hb'.gcd_eq.trans (Nat.gcd_one_left _))
  have hs : hits n z q a d = ((slice n z (q*d) b).card:ℝ) := by
    rw [hits,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext i
    simp only [slice,Finset.mem_filter]
    refine and_congr_right fun hi => ?_
    have hl := (Nat.zero_le n).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).1
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc,← Nat.modEq_iff_dvd' hl]
    exact and_congr ⟨fun h => h.trans hb.symm,fun h => h.trans hb⟩
      ⟨fun h => h.symm.trans hb'.symm,fun h => (h.trans hb').symm⟩
  have ht := Nat.totient_pos.mpr hq
  have hf : n/(↑(q*d:ℕ):ℝ) * model (mask (q*d) z) inv =
      n/(q.totient:ℝ) * (1/(d:ℝ)) * V z := by
    rw [Nat.cast_mul]
    field_simp
    linarith only [congrArg (fun x : ℝ => n*x) (convert hq hz hd)]
  have hw := MassClass.bounds (hq.trans_le hz) (Nat.mul_pos hq hd') hcop hr he n
  rw [mul_left_comm (↑n / ↑(q*d:ℕ):ℝ), hf,← mul_div_assoc _ _ (1-fee r),hf] at hw
  rw [hs,mul_left_comm _ (1-fee r),← mul_div_assoc _ _ (1-fee r)]
  exact hw

end BPSW.MassProgression

#check @BPSW.MassProgression.convert
#check @BPSW.MassProgression.bounds
#print axioms BPSW.MassProgression.convert
#print axioms BPSW.MassProgression.bounds
