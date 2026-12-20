import BPSW.NumberPlan

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.CleanScale BPSW.PrimeStage

namespace BPSW.NumberAt

variable {d X Y A E k j t u n : ℕ}

theorem sieve {c : ℝ} (hd : 0 < d) (hx : 0 < X) (hy : 0 < Y) (ha : 0 < A)
    (he : 0 < E) (ht : 0 < t) (hu : 0 < u) (hj : 0 < j) (hc : c ≤ 3*t)
    (hh : 2*A*u ≤ t) (hf : 192*A*(u*E^k)^2 ≤ t)
    (hn : 2*(d*(X*Y)) ≤ 2^n) (hl : 4*(A+1)*n*j^512 < u) :
    HitSieve.Bounds d X Y k E A c ((u:ℝ)/t) ((t:ℝ)/(j:ℝ)^512) := by
  have hp : u ≤ t := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*A)).trans hh
  have hm : Real.log (2*(↑(d*(X*Y):ℕ):ℝ)) ≤ n := by
    have hh' : (2:ℝ)*(↑(d*(X*Y):ℕ):ℝ) ≤ 2^n := by exact_mod_cast hn
    have h := Real.log_le_log (by positivity) hh'
    rw [Real.log_pow] at h
    linarith only [h,mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.2
      (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hp),
    ha,he,by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show A*u*2 ≤ t by linarith)
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 64*(A:ℝ))) (sq_nonneg _)).trans ?_
    have hf' : 192*(A:ℝ)*(u*(E:ℝ)^k)^2 ≤ (t:ℝ) := by exact_mod_cast hf
    field_simp
    linarith only [hf']
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
    have hl' : 4*((A:ℝ)+1)*n*(j:ℝ)^512 < u := by exact_mod_cast hl
    field_simp
    linarith only [hl']

open BPSW.NumberPlan BPSW.CutoffMenu

theorem at_index {T Z U P H W v z I V : ℕ} (x : Scalars X T Z U P H W)
    (a : Plan x v z) (s : Menu I) (i : Fin I)
    (hj : 0 < j) (hu : 0 < u) (hv : 0 < V) (hc : cap x ≤ 3*x.t)
    (hm : a.m ≤ 2^(s.n i)) (hp : a.p = (u:ℝ)/x.t)
    (hζ : a.ζ = 1/(j:ℝ)^128) (hε : a.ε = (x.t:ℝ)/(j:ℝ)^512)
    (hsc : (a.N*s.E i)^2 ≤ j^384)
    (hh : 2*exponent s V i*u ≤ x.t)
    (hf : 192*exponent s V i*(u*s.E i^a.width)^2 ≤ x.t)
    (hn : 2*(CleanNeeds.ceiling x*(X^x.K*(hi v)^2)) ≤ 2^n)
    (hl : 4*(exponent s V i+1)*n*j^512 < u) : At a s V i := by
  have he : 0 < s.E i := Nat.pos_of_dvd_of_pos (s.dvd i) (by have := s.hl; omega)
  have hx : 0 < X := x.hH.trans_le x.hX
  have hy := CleanScale.positive v
  refine ⟨hm,?_,?_⟩
  · rw [hε,hζ,← mul_assoc,← mul_pow]
    exact power (by positivity) (by exact_mod_cast hj) (by exact_mod_cast hsc)
  rw [hp,hε]
  exact sieve (by unfold CleanNeeds.ceiling; positivity) (by positivity) (by positivity)
    (by unfold exponent; positivity) he x.ht hu hj hc hh hf hn hl

end BPSW.NumberAt

#check @BPSW.NumberAt.sieve
#check @BPSW.NumberAt.at_index
#print axioms BPSW.NumberAt.sieve
#print axioms BPSW.NumberAt.at_index
