import BPSW.MinorScaledRows

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorRowsBound


open BPSW.MinorSieveSum BPSW.MinorSieveError BPSW.MinorScaledRows
variable {V e : ℕ} {B : ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ}

theorem mass_bound (hV : 0 < V) (he : 0 < e) (hb : ∀ s d, |B s d| ≤ 1)
    (hf : ∀ a r, |F a r| ≤ 15) : |mass V e B F| ≤ 30 := by
  have hv : 0 < (V:ℝ) := by positivity
  have hq : 0 < (e:ℝ) := by positivity
  have hden : ((denoms V e).card:ℝ)*e ≤ 2*V := by
    have hn : (denoms V e).card ≤ 2*V/e := by rw [denoms,Nat.card_Ioc]; exact Nat.sub_le _ _
    exact_mod_cast (Nat.le_div_iff_mul_le he).mp hn
  unfold mass
  rw [rows_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ denoms V e, (e:ℝ)/V*15 := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hs' : 0 < s := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hs).1
      have hs0 : 0 < (s:ℝ) := by positivity
      let t := (e:ℝ)/V*(1/(s:ℝ))
      have ht : 0 ≤ t := by unfold t; positivity
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d ∈ Finset.Ico 1 s, t * 1 * 15 := by
          refine Finset.sum_le_sum fun d _ => ?_
          unfold term
          change |t * B s d * _| ≤ _
          rw [abs_mul,abs_mul,abs_of_nonneg ht]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _ _) ht) (hf _ _)
            (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          have hh : ((Finset.Ico 1 s).card:ℝ) ≤ s := by
            exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico 1 s).card ≤ s)
          refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ t*1*15)).trans ?_
          unfold t
          field_simp
          exact le_rfl
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      field_simp
      linarith only [hden]

noncomputable def clean (V : ℕ) (S : Finset ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∑ x ∈ rows V 1, if clear S (x.1.gcd x.2) then term V 1 B F x else 0

theorem sieve {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    (hV : 0 < V) (hb : ∀ s d, |B s d| ≤ 1) (hf : ∀ a r, |F a r| ≤ 15)
    (hscale : ∀ T ∈ S.powerset, ∀ s d, B (val T*s) (val T*d) = B s d)
    {R : ℕ} (hR : 0 < R) {a E : ℝ} (ha : |a| ≤ 30) (he : 0 ≤ E)
    (h : ∀ e, 0 < e → e ≤ R → |mass V e B F-a| ≤ E) :
    |clean V S B F - (∏ p ∈ S, (1-1/(p:ℝ)^2))*a| ≤ 2*E + 1/(R:ℝ)*60 := by
  have hp (T) (ht : T ∈ S.powerset) : 0 < val T :=
    Finset.prod_pos fun p h => (hs p (Finset.mem_powerset.mp ht h)).pos
  let f (e : ℕ) := weight e * mass V e B F
  have eq : clean V S B F = ∑ T ∈ S.powerset, (-1:ℝ)^T.card * f (val T) := by
    rw [clean,MinorSieveSum.split hs]
    refine Finset.sum_congr rfl fun T ht => ?_
    exact congrArg ((-1:ℝ)^T.card * ·) (multiple (hp T ht) (hscale T ht) V F)
  rw [eq]
  apply MinorSieveSum.estimate hs hR f a he (by norm_num)
  · intro T ht hle
    unfold f
    have hw : 0 ≤ weight (val T) := by unfold weight; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (h _ (hp T ht) hle) hw
  · intro T ht _
    unfold f
    have hw : 0 ≤ weight (val T) := by unfold weight; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (mass_bound hV (hp T ht) hb hf) ha).trans (by norm_num))) hw

end BPSW.MinorRowsBound

#check @BPSW.MinorRowsBound.mass_bound
#check @BPSW.MinorRowsBound.sieve
#print axioms BPSW.MinorRowsBound.mass_bound
#print axioms BPSW.MinorRowsBound.sieve
