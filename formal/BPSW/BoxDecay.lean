import BPSW.BoxEstimate
import BPSW.SieveDyadic

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxRange BPSW.BoxEstimate BPSW.BoxPrice

namespace BPSW.BoxDecay

variable {x T Y Z z B H K : ℕ} (b : Data x T Y Z z B H K)

noncomputable def fst := 2*C*98^8
noncomputable def snd := 6*C*98^4

theorem limit {l : ℕ} (hz : 1 ≤ z) (hu : z ≤ 2^l) :
    0 ≤ top z ∧ top z ≤ 98*((l:ℝ)+1) := by
  have hh := Real.log_nonneg (by exact_mod_cast hz : 1 ≤ (z:ℝ))
  have hl := Real.log_le_log (by linarith [show (1:ℝ) ≤ z by exact_mod_cast hz] : (0:ℝ) < z)
    (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  have ht := mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.2 (Nat.cast_nonneg (α := ℝ) l)
  unfold top
  constructor
  · positivity
  linarith

theorem estimate {l : ℕ} (hx : x ≤ 2^l) (D : ℕ) :
    loss b D ((l+1)^9) l * ((l:ℝ)+1) ≤
      fst * ((l:ℝ)+1)^54 * D * BoxWeight.mass b.A b.k +
      snd * ((b.C:ℝ)^b.k)^2 * x / ((l:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := limit (by have := b.ht; have := b.hy; have := b.hz; have := b.hs; omega :
    1 ≤ z) (b.small.trans ((Nat.div_le_self x 2).trans hx))
  have hm : 0 ≤ BoxWeight.mass b.A b.k := by unfold BoxWeight.mass; positivity
  have hc : 0 < C := by unfold C; positivity
  unfold loss low high
  push_cast
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl hu 8) (by positivity)) (by positivity)).trans_eq ?_
    unfold fst
    generalize (l:ℝ)+1 = w
    ring
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl hu 4) (by positivity)) (by positivity)).trans_eq ?_
  unfold snd
  have hw : 0 < (l:ℝ)+1 := by positivity
  generalize (l:ℝ)+1 = w at hw ⊢
  field_simp

theorem eventual (t : ℕ) {μ ε J : ℝ} (ht : 0 < t) (hμ : 0 < μ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      fst * ((↑(t*n:ℕ):ℝ)+1)^54 ≤ ε*(2:ℝ)^n ∧
      snd * J^2 ≤ ε*μ*((↑(t*n:ℕ):ℝ)+1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (snd * J^2 / (ε*μ))
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N,
    SieveDyadic.dominates (fst*((t:ℝ)+1)^54/ε) 54] with n hn hn' hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < fst := by unfold fst C; positivity
  constructor
  · have hh : (↑(t*n:ℕ):ℝ)+1 ≤ ((t:ℝ)+1)*n := by
      rw [Nat.cast_mul,add_mul,one_mul]; exact add_le_add le_rfl hn1
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 54) hm.le).trans ?_
    rw [mul_pow,← mul_assoc]
    rw [div_mul_eq_mul_div,div_le_iff₀ hε,mul_comm _ ε] at hd
    exact hd
  rw [div_lt_iff₀ (by positivity)] at hN
  have hn2 : (N:ℝ) ≤ (↑(t*n:ℕ):ℝ) :=
    Nat.cast_le.mpr (hn'.trans (Nat.le_mul_of_pos_left _ ht))
  rw [mul_comm (ε*μ)]
  exact hN.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem negligible {n D l : ℕ} {μ ε : ℝ}
    (hx : x ≤ 2^l) (hd : D*2^n ≤ x) (hμ : 0 < μ) (he : 0 < ε)
    (hm : μ ≤ BoxWeight.mass b.A b.k)
    (h1 : fst * ((l:ℝ)+1)^54 ≤ ε*(2:ℝ)^n)
    (h2 : snd * ((b.C:ℝ)^b.k)^2 ≤ ε*μ*((l:ℝ)+1)) :
    loss b D ((l+1)^9) l * ((l:ℝ)+1) ≤ 2*ε*x*BoxWeight.mass b.A b.k := by
  refine (estimate b hx D).trans ?_
  have hd' : (D:ℝ)*2^n ≤ x := by exact_mod_cast hd
  have hw := hμ.le.trans hm
  have hh : fst * ((l:ℝ)+1)^54 * D ≤ ε*x := by
    refine (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg D)).trans ?_
    rw [mul_assoc,mul_comm _ (D:ℝ)]
    exact mul_le_mul_of_nonneg_left hd' he.le
  have hu : snd * ((b.C:ℝ)^b.k)^2 * x / ((l:ℝ)+1) ≤ ε*x*BoxWeight.mass b.A b.k := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg x)).trans ?_
    have h := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ ε*x*((l:ℝ)+1))
    linarith only [h]
  exact (add_le_add (mul_le_mul_of_nonneg_right hh hw) hu).trans_eq (by ring)

end BPSW.BoxDecay

#check @BPSW.BoxDecay.limit
#check @BPSW.BoxDecay.estimate
#check @BPSW.BoxDecay.eventual
#check @BPSW.BoxDecay.negligible
#print axioms BPSW.BoxDecay.limit
#print axioms BPSW.BoxDecay.estimate
#print axioms BPSW.BoxDecay.eventual
#print axioms BPSW.BoxDecay.negligible
