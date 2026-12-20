import BPSW.MinorDifference
import Mathlib.Data.Finset.Max

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorMarkTelescoping

open MinorSwapMean (World ave)
open MinorDifference (Q)
open MinorOrbit (sqNorm)

private theorem telescope_on {α : Type*} [LinearOrder α] {P : Finset ℕ}
    (K : Finset α) (a : α → ℕ) (f : World P → ℂ) :
    f - ave (K.image a) f =
      ∑ i ∈ K, ave ((K.filter (fun j => i < j)).image a) (Q (a i) f) := by
  induction K using Finset.induction_on_min with
  | empty => simp [MinorSwapMean.empty]
  | insert i K hmin ih =>
    have hi : i ∉ K := fun h => (lt_irrefl i) (hmin i h)
    have htop : (insert i K).filter (fun j => i < j) = K := by
      rw [Finset.filter_insert, if_neg (lt_irrefl i)]
      exact Finset.filter_eq_self.mpr hmin
    have htail (k : α) (hk : k ∈ K) :
        (insert i K).filter (fun j => k < j) = K.filter (fun j => k < j) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge (hmin k hk).le)]
    have hsum :
        (∑ k ∈ K, ave (((insert i K).filter (fun j => k < j)).image a) (Q (a k) f)) =
          ∑ k ∈ K, ave ((K.filter (fun j => k < j)).image a) (Q (a k) f) :=
      Finset.sum_congr rfl fun k hk => by rw [htail k hk]
    rw [Finset.image_insert, Finset.sum_insert hi, htop, hsum, ← ih, Q, MinorSwapMean.sub,
      MinorSwapMean.compose]
    rw [Finset.union_comm (K.image a) {a i}, Finset.singleton_union]
    abel

/-- Expand the part removed by the full average into one difference at a
time, averaging each difference over the later coordinates. -/
theorem telescoping {P : Finset ℕ} (I : Finset ℕ) (a : ↥I → ℕ) (f : World P → ℂ) :
    f - ave (Finset.univ.image a) f =
      ∑ i : ↥I, ave (((Finset.univ : Finset ↥I).filter (fun j => i < j)).image a) (Q (a i) f) :=
  telescope_on Finset.univ a f

theorem bound {P : Finset ℕ} (I : Finset ℕ) (a : ↥I → ℕ) (f : World P → ℂ)
    (L : World P → Prop) :
    sqNorm (fun w => if L w then (f - ave (Finset.univ.image a) f) w else 0) ≤
      (I.card:ℝ)*∑ i : ↥I,
        sqNorm (fun w => if L w then
          ave (((Finset.univ : Finset ↥I).filter (fun j => i < j)).image a) (Q (a i) f) w
          else 0) := by
  let F (i : ↥I) (w : World P) :=
    if L w then ave (((Finset.univ : Finset ↥I).filter (fun j => i < j)).image a) (Q (a i) f) w
    else 0
  have hp (w : World P) : (if L w then (f - ave (Finset.univ.image a) f) w else 0) =
      ∑ i : ↥I, F i w := by
    rw [telescoping I a f]
    by_cases hw : L w
    · simp only [F, if_pos hw, Finset.sum_apply]
    · simp only [F, if_neg hw, Finset.sum_const_zero]
  calc
    _ = ∑ w : World P, ‖∑ i : ↥I, F i w‖^2 := by simp only [sqNorm, hp]
    _ ≤ ∑ w : World P, (I.card:ℝ)*(∑ i : ↥I, ‖F i w‖^2) := by
      refine Finset.sum_le_sum fun w _ => ?_
      simpa only [Finset.card_univ, Fintype.card_coe] using
        ArcCauchy.single (Finset.univ : Finset ↥I) (fun i => F i w)
    _ = _ := by
      simp only [sqNorm, ← Finset.mul_sum]
      rw [Finset.sum_comm]

end BPSW.MinorMarkTelescoping

#check @BPSW.MinorMarkTelescoping.telescoping
#check @BPSW.MinorMarkTelescoping.bound
#print axioms BPSW.MinorMarkTelescoping.telescoping
#print axioms BPSW.MinorMarkTelescoping.bound
