import BPSW.MomentStep
import BPSW.MarkBudget

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentInduction


open BPSW.MomentGrid BPSW.MomentMass BPSW.MomentSquare BPSW.MomentFibre
variable {k r n b s t C v u : ℕ}

def AtLevel (k r n b t C : ℕ) : Prop :=
  ∀ (a l : ℤ), l ≠ 0 → ∀ w : Grid k r → ℝ, (∀ x, 0 ≤ w x) →
    2^(n*K k) * H w b (2^n) a l t ≤
      2^(C + n*(2*b)) * mass w b (2^n) a l

theorem stop (hn : n < k^4) (hc : k^6 ≤ C) : AtLevel k r n b t C := by
  intro a l _ w hw
  have he : n * K k ≤ C := calc
    _ ≤ k^4 * k^2 := Nat.mul_le_mul hn.le ((Nat.le_add_right _ _).trans_eq (degrees k))
    _ ≤ _ := by rwa [← pow_add]
  refine (mul_le_mul_of_nonneg_left (terminal hw b (2^n) a l t) (by positivity)).trans ?_
  rw [← mul_assoc,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.add_le_add_right he _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

def fee (k v : ℕ) := v*Km k + k^2 + k^4*k^2

private theorem price_le (k v : ℕ) : (price k v (k^4):ℝ) ≤ 2^(fee k v) := by
  have hu : k^k ≤ (2:ℕ)^(k^2) := by
    rw [sq,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hh : price k v (k^4) ≤ 2^(fee k v) := by
    unfold price fee
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
  exact_mod_cast hh

theorem cost (hk : 2^20 ≤ k) (hs : s ≤ (k^2+1)*k)
    (he : n = v+u) (hv : v*k ≤ n+k) :
    v*K k + ((2+2*s+v*(2*s)) + ((C+u*(2*s)) + (n*k + fee k v))) ≤
      C + 2*k^6 + n*(2*(k+s)) := by
  have hl := MarkBudget.step hk hs
  have ht := Nat.mul_le_mul_right k hv
  have ha := congrArg (v * ·) (degrees k)
  unfold fee
  subst n
  nlinarith only [hl,ht,ha]

private theorem mean {P : ℕ} (hP : 0 < P) {A M E H₀ : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (f : Fin P → ℝ) (hh : P * H₀ ≤ A * ∑ i, f i)
    (hf : ∀ i, M * f i ≤ E) : M * H₀ ≤ A * E := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P by positivity)
  calc
    _ = M * (P * H₀) := by ring
    _ ≤ M * (A * ∑ i, f i) := mul_le_mul_of_nonneg_left hh hM
    _ = A * ∑ i, M * f i := by rw [← Finset.mul_sum]; ring
    _ ≤ A * ∑ _i : Fin P, E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hf i)) hA
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem prev (hk : 2^20 ≤ k) (hs : 1 ≤ s) (hs' : s ≤ (k^2+1)*k)
    (ht : 2*k^2*2^(t*k) ≤ 2^(k^4)) (hn : k^4 ≤ n) (he : n = v+u)
    (hv : n ≤ v*k) (hv' : v*k ≤ n+k) (ih : AtLevel k r u s (t+1) C) :
    AtLevel k r n (k+s) t (C+2*k^6) := by
  intro a l hl w hw
  let w' := MomentSquare.next w (T k (2^n) (k^4)) a l
  let D := mass w (k+s) (2^n) a l
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let f := fun c : Fin (2^v) => H w' s (2^u) (a+l*c.val) (l*↑(2^v:ℕ)) (t+1)
  have hz : (2:ℕ)^n = 2^v * 2^u := by rw [he,pow_add]
  have h1 : (↑(2^v:ℕ):ℝ) * H w (k+s) (2^n) a l t ≤
      2^(2+2*s+v*(2*s)) * ∑ c, f c := by
    have hh := MomentStep.step (by positivity) hz hs (pow_dvd_pow _ hn) ht a l hw
    rw [Nat.cast_pow (α:=ℝ) 2 v,Nat.cast_ofNat,← pow_mul,← pow_add] at hh
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact hh
  have h2 (c : Fin (2^v)) :
      2^(u*K k) * f c ≤ 2^((C+u*(2*s))+(n*k+fee k v)) * D := by
    have hp : l*↑(2^v:ℕ) ≠ 0 := mul_ne_zero hl (by positivity)
    have hw' (x) : 0 ≤ w' x := mul_nonneg (hw x) (sq_nonneg _)
    refine (ih _ _ hp _ hw').trans ?_
    have hf := mass_step (by omega : 1 ≤ k) (MarkBudget.distinct hk)
      (Nat.pow_le_pow_right (by decide) hv) hl hz c w s a
    rw [pow_add (2:ℝ) (C+u*(2*s)) _,mul_assoc]
    refine mul_le_mul_of_nonneg_left (hf.trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hd
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,pow_add]
    exact mul_le_mul_of_nonneg_left (price_le k v) (by positivity)
  have h3 := mean (by positivity) (by positivity) (by positivity) f h1 h2
  rw [← mul_assoc,← pow_add] at h3
  calc
    _ = 2^(v*K k) * (2^(u*K k) * H w (k+s) (2^n) a l t) := by
      rw [← mul_assoc,← pow_add,← add_mul,← he]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 2^(v*K k) by positivity)).trans (by
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (cost hk hs' he hv')) hd)

end BPSW.MomentInduction

#check @BPSW.MomentInduction.stop
#check @BPSW.MomentInduction.cost
#check @BPSW.MomentInduction.prev
#print axioms BPSW.MomentInduction.stop
#print axioms BPSW.MomentInduction.cost
#print axioms BPSW.MomentInduction.prev
