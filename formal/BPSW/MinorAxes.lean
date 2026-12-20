import BPSW.MinorAxis

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAxes


open BPSW.MinorAxis BPSW.MinorHull BPSW.MinorScore BPSW.MinorScaledRows

variable {R V e m K : ℕ} {B : ℕ → ℕ → ℝ} {P : ℝ → ℝ → Prop}
noncomputable def vol (R : ℕ) (P : ℝ → ℝ → Prop) :=
  1/(R:ℝ)*∑ j ∈ Finset.range R, 1/(R:ℝ)*∑ q ∈ Finset.Ico R (2*R), bit (P (mid R q) (mid R j))

theorem length (he : 0 < e) (hV : 0 < V) :
    (e:ℝ)/V*(denoms V e).card ≤ 2 := by
  have hn : (denoms V e).card ≤ 2*V/e := by rw [denoms,Nat.card_Ioc]; exact Nat.sub_le _ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (V:ℝ)),mul_comm (e:ℝ)]
  exact_mod_cast (Nat.le_div_iff_mul_le he).mp hn

private theorem denoms_mem (he : 0 < e) {s} (hs : s ∈ denoms V e) :
    V < e*s ∧ e*s ≤ 2*V := by
  rw [denoms,Finset.mem_Ioc,Nat.div_lt_iff_lt_mul he,Nat.le_div_iff_mul_le he,
    mul_comm s e] at hs
  exact hs

theorem bound (hr : 0 < R) (hv : 0 < V) (he : 0 < e) (hre : R*e ≤ V)
    (hm : 0 < m) (hb : ∀ s i, 0 ≤ B s i ∧ B s i ≤ 1/(m:ℝ))
    (hp : ∀ s i, B s (i+m) = B s i) (hq : ∀ s i, B (s+m) i = B s i)
    (ha : ∀ u, 1 < u → u ≤ 2 → Cuts (P u) K)
    (hi : ∀ r, 0 < r → r < 1 → interval (fun u => P u r)) :
    |mass V e B (fun u r => bit (P u r)) -
      mean m (fun s => mean m (B s)) * vol R P| ≤ 18*((K:ℝ)+1)/R := by
  let A (s : ℕ) := mean m (B s)
  let u (s : ℕ) := (e:ℝ)*s/V
  let b (s j : ℕ) := bit (P (u s) (mid R j))
  let c (j : ℕ) := 1/(R:ℝ)*∑ q ∈ Finset.Ico R (2*R), bit (P (mid R q) (mid R j))
  let v : ℝ := (e:ℝ)/V
  let X : ℝ := v*∑ s ∈ denoms V e, A s * (1/(R:ℝ)*∑ j ∈ Finset.range R, b s j)
  have vr : 0 < (R:ℝ) := by positivity
  have vv : 0 < (V:ℝ) := by positivity
  have vp : 0 < v := by unfold v; positivity
  have hr' : (R:ℝ) ≤ (V:ℝ)/e := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hre)
  have error (s) (hs : s ∈ denoms V e) :
      |(∑ i ∈ Finset.Ico 1 s, term V e B (fun a r => bit (P a r)) (s,i)) -
        v*(A s*(1/(R:ℝ)*∑ j ∈ Finset.range R, b s j))| ≤
        v*(((K:ℝ)+1)*(6/R)) := by
    obtain ⟨hl,hu⟩ := denoms_mem he hs
    have hs' : R ≤ s := le_of_lt (Nat.lt_of_mul_lt_mul_left (by
      rw [mul_comm e R]; exact hre.trans_lt hl : e*R < e*s))
    have hu' : 1 < u s ∧ u s ≤ 2 := by
      unfold u
      rw [lt_div_iff₀ vv,one_mul,div_le_iff₀ vv]
      exact_mod_cast And.intro hl hu
    have h := angle (hr.trans_le hs') hr (ha _ hu'.1 hu'.2) hm (hb s) (hp s)
    have hh : 4/(s:ℝ)+2/R ≤ 6/(R:ℝ) := calc
      _ ≤ 4/(R:ℝ)+2/R := add_le_add (div_le_div_of_nonneg_left (by norm_num) vr (by exact_mod_cast hs')) le_rfl
      _ = _ := by ring
    have heq : (∑ i ∈ Finset.Ico 1 s, term V e B (fun a r => bit (P a r)) (s,i)) =
        v*(1/(s:ℝ)*(∑ i ∈ Finset.Ico 1 s, B s i * bit (P (u s) ((i:ℝ)/s)))) := by
      simp only [Finset.mul_sum,term,v,u,mul_assoc]
    rw [heq,← mul_sub,abs_mul,abs_of_pos vp]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hh (by positivity))) vp.le
  have hX : |mass V e B (fun a r => bit (P a r)) - X| ≤ 2*(((K:ℝ)+1)*(6/R)) := by
    unfold mass X
    rw [rows_sum,Finset.mul_sum _ _ v,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum error).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ v]
    exact mul_le_mul_of_nonneg_right (length he hv) (by positivity)
  have hav (s) : 0 ≤ A s ∧ A s ≤ 1/(m:ℝ) := MinorMeshWeight.average_bounds _ m hm (hb s)
  have hper (s) : A (s+m) = A s := by simp only [A,mean,hq]
  have he' (j) (hj : j ∈ Finset.range R) :
      |v*(∑ s ∈ denoms V e, A s * b s j) - mean m A * c j| ≤ 6/(R:ℝ) := by
    obtain ⟨hl,hu⟩ := (half hr j).mp hj
    refine (short hv he hr (hi _ hl hu) hm hav hper).trans ?_
    exact (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) vr hr')
      (le_refl (2/(R:ℝ)))).trans_eq (by ring)
  have eX : X = 1/(R:ℝ)*∑ j ∈ Finset.range R, v*∑ s ∈ denoms V e, A s * b s j := by
    simp only [X,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
  have hY : |X - mean m A * vol R P| ≤ 6/(R:ℝ) := by
    rw [eX,show vol R P = 1/(R:ℝ)*∑ j ∈ Finset.range R, c j from rfl,
      mul_left_comm (mean m A),Finset.mul_sum _ _ (mean m A),← mul_sub,← Finset.sum_sub_distrib,
      abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/R)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum he')) (by positivity : (0:ℝ) ≤ 1/R)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  refine (abs_sub_le _ X _).trans ((add_le_add hX hY).trans ?_)
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) K]

end BPSW.MinorAxes

#check @BPSW.MinorAxes.length
#check @BPSW.MinorAxes.bound
#print axioms BPSW.MinorAxes.length
#print axioms BPSW.MinorAxes.bound
