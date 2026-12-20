import BPSW.MinorScoreMesh
import BPSW.MinorScaledRows
import Mathlib.Tactic.FieldSimp

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAxis


open BPSW.MinorHull BPSW.MinorScore BPSW.MinorScaledRows

noncomputable def mean (m : ℕ) (f : ℕ → ℝ) := (∑ i : Fin m, f i.val) / m
noncomputable def mid (R i : ℕ) := node R (1/2) i
noncomputable def bit (P : Prop) : ℝ := if P then 1 else 0

variable {P : ℝ → Prop} {R s e V K m : ℕ} {f : ℕ → ℝ}

theorem half (hr : 0 < R) (i : ℕ) :
    i ∈ Finset.range R ↔ 0 < mid R i ∧ mid R i < 1 := by
  have h : 0 < (R:ℝ) := by positivity
  rw [Finset.mem_range,mid,node,div_lt_iff₀ h,one_mul]
  refine ⟨fun hi => ⟨by positivity,?_⟩,fun hi => ?_⟩
  · linarith only [show (i:ℝ)+1 ≤ R by exact_mod_cast hi]
  · exact_mod_cast (show (i:ℝ) < R by linarith only [hi.2])

private theorem normalize {x r c u v k : ℝ} (hx : 0 < x)
    (h : |u-x/r*c*v| ≤ k*(4+2*(x/r))) :
    |1/x*u-c*(1/r*v)| ≤ k*(4/x+2/r) := by
  have hn : x ≠ 0 := hx.ne'
  rw [show 1/x*u-c*(1/r*v) = (u-x/r*c*v)/x by field_simp,
    abs_div,abs_of_pos hx]
  refine (div_le_div_of_nonneg_right h hx.le).trans_eq ?_
  field_simp

private theorem as_sum (S : Finset ℕ) (A : ℕ → Prop) :
    ((S.filter A).card:ℝ) = ∑ i ∈ S, bit (A i) := by
  simp only [bit,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem angle (hs : 0 < s) (hr : 0 < R) (hc : Cuts P K) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |1/(s:ℝ)*(∑ i ∈ Finset.Ico 1 s, f i * bit (P ((i:ℝ)/s))) -
      mean m f * (1/(R:ℝ)*∑ j ∈ Finset.range R, bit (P (mid R j)))| ≤
    ((K:ℝ)+1)*(4/(s:ℝ)+2/(R:ℝ)) := by
  let D := fun a : ℝ => 0 < a ∧ a < 1
  have hD : interval D := fun _ _ _ hab hbc ha hc => ⟨ha.1.trans_le hab,hbc.trans_lt hc.2⟩
  have hu (i : ℕ) : i ∈ Finset.Ico 1 s ↔ D (node s 0 i) := by
    have hs0 : 0 < (s:ℝ) := by positivity
    simp only [D,node,add_zero,Finset.mem_Ico,lt_div_iff₀ hs0,zero_mul,div_lt_iff₀ hs0,
      one_mul,Nat.cast_lt,Nat.cast_pos]
    omega
  have hl (a : ℝ) (ha : D a) : -1 ≤ (s:ℝ)*a-0 ∧ -1 ≤ (R:ℝ)*a-1/2 := by
    have := ha.1
    constructor <;> linarith only [show 0 ≤ (s:ℝ)*a by positivity,show 0 ≤ (R:ℝ)*a by positivity]
  have h := MinorScoreMesh.bound hc hD (by positivity) (by positivity) hl
    ((Finset.Ico 1 s).filter (fun i => P (node s 0 i)))
    ((Finset.range R).filter (fun j => P (mid R j)))
    (fun i => by rw [Finset.mem_filter,hu])
    (fun j => by rw [Finset.mem_filter,half hr]; rfl) f m hm hf hp
  rw [as_sum,Finset.sum_filter] at h
  have hh := normalize (by positivity) h
  simpa only [mean,mid,node,add_zero,bit,mul_ite,mul_one,mul_zero] using hh

theorem edge (hr : 0 < R) (i : ℕ) :
    i ∈ Finset.Ico R (2*R) ↔ 1 < mid R i ∧ mid R i ≤ 2 := by
  have h : 0 < (R:ℝ) := by positivity
  rw [Finset.mem_Ico,mid,node,lt_div_iff₀ h,one_mul,div_le_iff₀ h]
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · linarith only [show (R:ℝ) ≤ i by exact_mod_cast hl]
    · linarith only [show (i:ℝ)+1 ≤ 2*R by exact_mod_cast hu]
  rintro ⟨hl,hu⟩
  have h1 : R < i+1 := by exact_mod_cast (show (R:ℝ) < i+1 by linarith only [hl])
  exact ⟨by omega,by exact_mod_cast (show (i:ℝ) < 2*R by linarith only [hu])⟩

theorem short (hv : 0 < V) (he : 0 < e) (hr : 0 < R) (hi : interval P) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(e:ℝ)/V*(∑ i ∈ denoms V e, f i * bit (P ((e:ℝ)*i/V))) -
      mean m f * (1/(R:ℝ)*∑ j ∈ Finset.Ico R (2*R), bit (P (mid R j)))| ≤
      4/((V:ℝ)/e)+2/(R:ℝ) := by
  let x := (V:ℝ)/e
  have hx : 0 < x := by unfold x; positivity
  let Q := fun a : ℝ => (1 < a ∧ a ≤ 2) ∧ P a
  have hQ : interval Q := fun a b c hab hbc ha hc =>
    ⟨⟨ha.1.1.trans_le hab,hbc.trans hc.1.2⟩,hi a b c hab hbc ha.2 hc.2⟩
  have hn (i : ℕ) : node x 0 i = (e:ℝ)*i/V := by
    rw [node,add_zero,show x = (V:ℝ)/e from rfl,div_div_eq_mul_div,mul_comm]
  have hu (i : ℕ) : i ∈ denoms V e ↔ 1 < node x 0 i ∧ node x 0 i ≤ 2 := by
    have hv' : 0 < (V:ℝ) := by positivity
    rw [denoms,Finset.mem_Ioc,Nat.div_lt_iff_lt_mul he,Nat.le_div_iff_mul_le he,
      mul_comm i e,hn,lt_div_iff₀ hv',one_mul,div_le_iff₀ hv']
    norm_cast
  have hl (a : ℝ) (ha : Q a) : -1 ≤ x*a-0 ∧ -1 ≤ (R:ℝ)*a-1/2 := by
    have ha' := zero_lt_one.trans ha.1.1
    constructor <;> linarith only [show 0 ≤ x*a by positivity,show 0 ≤ (R:ℝ)*a by positivity]
  have h := MinorHull.bound hQ hx (by positivity) hl
    ((denoms V e).filter (fun i => P (node x 0 i)))
    ((Finset.Ico R (2*R)).filter (fun j => P (mid R j)))
    (fun i => by rw [Finset.mem_filter,hu])
    (fun j => by rw [Finset.mem_filter,edge hr]; rfl) f m hm hf hp
  rw [as_sum,Finset.sum_filter] at h
  have hh := normalize (k:=1) hx (h.trans_eq (one_mul _).symm)
  simpa only [hn,mean,bit,mul_ite,mul_one,mul_zero,one_mul,show 1/x=(e:ℝ)/V by
    rw [one_div,inv_div]] using hh

end BPSW.MinorAxis

#check @BPSW.MinorAxis.half
#check @BPSW.MinorAxis.angle
#check @BPSW.MinorAxis.edge
#check @BPSW.MinorAxis.short
#print axioms BPSW.MinorAxis.half
#print axioms BPSW.MinorAxis.angle
#print axioms BPSW.MinorAxis.edge
#print axioms BPSW.MinorAxis.short
