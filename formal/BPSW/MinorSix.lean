import BPSW.MinorPairPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorSix


open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

open BPSW.MinorPairPrice
variable {ι : Type} {E : Finset ι} {k l : ι → ℝ} {a b c d : ι → World P → ℂ}

def Limits (E : Finset ι) (k : ι → ℝ) (u v F : ℝ) (a b : ι → World P → ℂ) :=
  weight E k a ≤ F*v ∧ weight E k b * (u*v) ≤ F

noncomputable def price (E : Finset ι) (k : ι → ℝ) (a b c d : ι → World P → ℂ) :=
  fee E k b c + fee E k a d + fee E k b d

variable {u v F G : ℝ}

theorem triple (hk : ∀ e ∈ E, 0 ≤ k e) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hf : Limits E k u v F a b) (hg : Limits E k u v G c d) :
    price E k a b c d ^ 2 * u ≤ 9*(F*G) := by
  have hu' := zero_lt_one.trans_le hu
  have hv' := zero_lt_one.trans_le hv
  have h : weight E k d ≤ G :=
    (le_mul_of_one_le_right (nonneg E k d hk) (one_le_mul_of_one_le_of_one_le hu hv)).trans hg.2
  have h' := h.trans (le_mul_of_one_le_right ((nonneg E k d hk).trans h) hv)
  exact tri hu'.le (left E k b c hk hf.2 hg.1 hu'.le hv')
    (right E k a d hk hf.1 hg.2 hu'.le hv') (left E k b d hk hf.2 h' hu'.le hv')

noncomputable def rem (E : Finset ι) (K : ι → ℂ) (a b c d : ι → World P → ℂ) :=
  ∑ e ∈ E, K e * (pair (b e) (c e) + pair (a e) (d e) + pair (b e) (d e))

variable {K : ι → ℂ}
theorem major (hk : ∀ e ∈ E, ‖K e‖ ≤ k e + l e) :
    ‖rem E K a b c d‖ ≤ price E k a b c d + price E l a b c d := by
  refine (norm_sum_le _ _).trans ?_
  simp only [price,fee,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  rw [norm_mul]
  have h := (norm_add_le (pair (b e) (c e) + pair (a e) (d e)) (pair (b e) (d e))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  exact (mul_le_mul (hk e he) h (norm_nonneg _) ((norm_nonneg _).trans (hk e he))).trans_eq
    (by ring)

theorem bound {r : ℝ} (hr : 2 ≤ r) (hk : ∀ e ∈ E, 0 ≤ k e) (hl : ∀ e ∈ E, 0 ≤ l e)
    (hK : ∀ e ∈ E, ‖K e‖ ≤ k e + l e)
    (hf : Limits E k (r^62) 1 F a b) (hg : Limits E k (r^62) 1 G c d)
    (hf' : Limits E l (r^62) (r^193) F a b) (hg' : Limits E l (r^62) (r^193) G c d) :
    ‖rem E K a b c d‖^2*r^56 ≤ F*G := by
  have h1 : 1 ≤ r := by linarith
  have x := triple hk (one_le_pow₀ h1) le_rfl hf hg
  have y := triple hl (one_le_pow₀ h1) (one_le_pow₀ h1) hf' hg'
  have h0 : 0 ≤ r := zero_le_one.trans h1
  have h6 : 36*r^56 ≤ r^62 := by
    rw [show 62=6+56 by decide,pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_trans (by norm_num : (36:ℝ) ≤ 2^6) (pow_le_pow_left₀ (by norm_num) hr _)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (major (a:=a) (b:=b) (c:=c) (d:=d) hK) 2
  have hs : ‖rem E K a b c d‖^2 ≤ 2*(price E k a b c d^2+price E l a b c d^2) := by
    linarith only [hh,sq_nonneg (price E k a b c d - price E l a b c d)]
  linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg h0 62),
    mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖rem E K a b c d‖),x,y]

end BPSW.MinorSix

#check @BPSW.MinorSix.triple
#check @BPSW.MinorSix.major
#check @BPSW.MinorSix.bound
#print axioms BPSW.MinorSix.triple
#print axioms BPSW.MinorSix.major
#print axioms BPSW.MinorSix.bound
