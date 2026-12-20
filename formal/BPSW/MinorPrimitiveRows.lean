import BPSW.MinorRowsBound
import BPSW.MinorRowLaw

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPrimitiveRows


open BPSW.MinorLine BPSW.MinorFrame BPSW.MinorRowMean BPSW.MinorScaledRows
open BPSW.MinorSieveError BPSW.MinorSieveSum BPSW.MinorRowsBound

def allP (V : ℕ) := (Finset.Icc 1 (2*V)).filter Nat.Prime
noncomputable def kappa (V : ℕ) := sigma (allP V)
noncomputable def rho (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1/((p:ℝ)+1))
noncomputable def prim (V : ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∑ x ∈ rows V 1, if x.1.Coprime x.2 then term V 1 B F x else 0

variable {V R : ℕ} {T : Finset ℕ} {z : ℕ → Vec} {F : ℝ → ℝ → ℝ}

private theorem prime {p : ℕ} (hp : p ∈ allP V) : p.Prime := (Finset.mem_filter.mp hp).2

private theorem sigma_bounds (ht : ∀ p ∈ T, p.Prime) : 0 ≤ sigma T ∧ sigma T ≤ 1 := by
  have h (p) (hp : p ∈ T) : 0 ≤ 1-1/(p:ℝ)^2 := by
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (ht p hp).one_le
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h1) |>.trans
      (by simp))
  exact ⟨Finset.prod_nonneg h,Finset.prod_le_one h (fun _ _ => sub_le_self _ (by positivity))⟩

theorem kappa_bounds (V : ℕ) : 0 ≤ kappa V ∧ kappa V ≤ 1 :=
  sigma_bounds fun _ hp => prime hp

theorem coprime_sum (T : Finset ℕ) (z : ℕ → Vec) (F : ℝ → ℝ → ℝ) (V : ℕ) :
    prim V (row T z) F = clean V (allP V \ T) (row T z) F := by
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hc : x.1.Coprime x.2
  · have h : clear (allP V \ T) (x.1.gcd x.2) := by
      intro p hp hd
      rw [show x.1.gcd x.2 = 1 from hc] at hd
      exact (prime (Finset.mem_sdiff.mp hp).1).ne_one (Nat.dvd_one.mp hd)
    rw [if_pos hc,if_pos h]
  rw [if_neg hc]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hc
  obtain ⟨hs,hd⟩ := Nat.dvd_gcd_iff.mp hd
  by_cases ht : p ∈ T
  · simp only [term,MinorRowLaw.zero ht hs hd,mul_zero,zero_mul,ite_self]
  have hh := (MinorScaledRows.mem (by decide : 0 < 1) x).mp hx
  simp only [one_mul] at hh
  have ha : p ∈ allP V := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le,
    (Nat.le_of_dvd (Nat.zero_lt_of_lt hh.1) hs).trans hh.2.1⟩,hp⟩
  rw [if_neg (show ¬clear (allP V \ T) (x.1.gcd x.2) from fun h =>
    h p (Finset.mem_sdiff.mpr ⟨ha,ht⟩) (Nat.dvd_gcd hs hd))]

theorem estimate (hV : 0 < V) (hR : 0 < R) (ht : T ⊆ allP V)
    (hz : ∀ p ∈ T, primitive (z p)) (hf : ∀ a r, |F a r| ≤ 15)
    {I E : ℝ} (hi : |I| ≤ 15) (he : 0 ≤ E)
    (h : ∀ e, 0 < e → e ≤ R →
      |mass V e (row T z) F - avg (modN T) (fun s => avg (modN T) (row T z s))*I| ≤ E) :
    |prim V (row T z) F - kappa V*(I*rho T)| ≤ 2*E + 1/(R:ℝ)*60 := by
  have hp : ∀ p ∈ T, p.Prime := fun p h => prime (ht h)
  have hq : ∀ p ∈ allP V \ T, p.Prime := fun _ h => prime (Finset.mem_sdiff.mp h).1
  have hscale (U) (hu : U ∈ (allP V \ T).powerset) :
      ∀ s d, row T z (val U*s) (val U*d) = row T z s d := by
    refine MinorRowLaw.scale hp (fun p hpt hd => ?_) z
    have hpu : ∀ i ∈ U, i.Prime := fun i hi => hq i (Finset.mem_powerset.mp hu hi)
    have hv : 0 < val U := Finset.prod_pos fun i hi => (hpu i hi).pos
    have hh : p ∈ (val U).primeFactors := Nat.mem_primeFactors.mpr ⟨hp p hpt,hd,hv.ne'⟩
    rw [show (val U).primeFactors = U from Nat.primeFactors_prod hpu] at hh
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hu hh)).2 hpt
  have hb (s d) : |row T z s d| ≤ 1 := by
    obtain ⟨hl,hu⟩ := bounds T z s d
    rw [abs_of_nonneg hl]
    exact hu.trans (one_div_le_one_div_of_le zero_lt_one
      (by exact_mod_cast (show 1 ≤ modN T from MinorRowLaw.pos hp)) |>.trans (by simp))
  let a := avg (modN T) (fun s => avg (modN T) (row T z s))*I
  have ha : a = sigma T*rho T*I := by unfold a; rw [value hp hz]; rfl
  have hlo : 0 ≤ rho T := Finset.prod_nonneg fun _ _ => by positivity
  have hhi : rho T ≤ 1 := Finset.prod_le_one (fun _ _ => by positivity)
    (fun p _ => by rw [div_le_iff₀ (by positivity)]; simp)
  have ha' : |a| ≤ 30 := by
    rw [ha,abs_mul,abs_of_nonneg (mul_nonneg (sigma_bounds hp).1 hlo)]
    exact (mul_le_mul (mul_le_mul (sigma_bounds hp).2 hhi hlo zero_le_one) hi
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hg := sieve hq hV hb hf hscale hR ha' he h
  have hh : sigma (allP V \ T) * a = kappa V*(I*rho T) := by
    rw [ha,kappa,show sigma (allP V) = sigma (allP V \ T)*sigma T from
      (Finset.prod_sdiff ht).symm]
    ring
  rw [coprime_sum,← hh]
  exact hg

end BPSW.MinorPrimitiveRows

#check @BPSW.MinorPrimitiveRows.kappa_bounds
#check @BPSW.MinorPrimitiveRows.coprime_sum
#check @BPSW.MinorPrimitiveRows.estimate
#print axioms BPSW.MinorPrimitiveRows.kappa_bounds
#print axioms BPSW.MinorPrimitiveRows.coprime_sum
#print axioms BPSW.MinorPrimitiveRows.estimate
