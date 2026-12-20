import BPSW.MinorSupport
import BPSW.MinorDoubling

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorReturn


open BPSW.MinorAction BPSW.MinorNear BPSW.MinorSupport
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {P : α → Pos} {U H : ℕ}
  {w B C : ℝ} {f g : α → ℂ} {F : Pos → ℂ}

noncomputable def moment (E : Finset α) (K : α → α → ℂ) (P : α → Pos)
    (w : ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ E.image P, energy E w ((act E K)^[q] (fibre P p))

theorem point (h : Geometry E K P U H) (hf : ∀ x ∈ E, f x = F (P x))
    (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ B) (q : ℕ) (x : α) (hx : x ∈ E) :
    ‖(act E K)^[q] f x‖^2 ≤ ↑(16*(1024*q*H+1):ℕ) * (B^2 *
      ∑ p ∈ E.image P, ‖(act E K)^[q] (fibre P p) x‖^2) := by
  let t (p : Pos) := (act E K)^[q] (fibre P p) x
  let S := rows E K P q x
  have hs : S ⊆ E.image P := Finset.filter_subset _ _
  have he : (act E K)^[q] f x = ∑ p ∈ S, F p * t p := by
    rw [expand hf _ _ _ hx]
    symm
    apply Finset.sum_subset hs
    intro p hp hn
    have hz : t p = 0 := by
      by_contra hh
      exact hn (Finset.mem_filter.mpr ⟨hp,hh⟩)
    rw [hz,mul_zero]
  rw [he]
  refine (ArcCauchy.single S _).trans (mul_le_mul (by exact_mod_cast MinorSupport.card h q x hx)
    ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s:=S) (g:=fun p => B^2 * ‖t p‖^2) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  intro p hp
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hB p (hs hp)) _) (sq_nonneg _)

theorem norm_energy (h : Geometry E K P U H) (hw : 0 ≤ w)
    (hf : ∀ x ∈ E, f x = F (P x)) (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ B) (q : ℕ) :
    energy E w ((act E K)^[q] f) ≤ ↑(16*(1024*q*H+1):ℕ) * B^2 * moment E K P w q := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (point h hf hB q)) hw).trans_eq ?_
  unfold moment energy
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm,← Finset.mul_sum]
  ring

theorem contract (h : Geometry E K P U H) (hs : MinorAction.Symm E K)
    (hw : 0 ≤ w) (hc : 0 < C) (hf : ∀ x ∈ E, f x = F (P x))
    (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ B)
    (he : energy E w f ≤ C) (hg : energy E w g ≤ C) (j : ℕ) :
    ‖form E w f (act E K g)‖^(2*2^j)*C ≤
      C^(2*2^j)*↑(16*(1024*2^j*H+1):ℕ)*B^2*moment E K P w (2^j) := by
  refine (MinorDoubling.bound hs hw hc he hg j).trans ?_
  rw [mul_assoc (C^_) _ (B^2),mul_assoc (C^_)]
  exact mul_le_mul_of_nonneg_left (norm_energy h hw hf hB _) (pow_nonneg hc.le _)

end BPSW.MinorReturn

#check @BPSW.MinorReturn.point
#check @BPSW.MinorReturn.norm_energy
#check @BPSW.MinorReturn.contract
#print axioms BPSW.MinorReturn.point
#print axioms BPSW.MinorReturn.norm_energy
#print axioms BPSW.MinorReturn.contract
