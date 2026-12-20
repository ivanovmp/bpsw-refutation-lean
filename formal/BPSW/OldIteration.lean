import BPSW.OldExtension
import BPSW.OldUnion
import BPSW.OldBernoulliClass

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldIteration

open JointBernoulli OldUnion OldBernoulliClass OldExtension

variable {ι G : Type*} [CommGroup G]

private theorem wpos (S : Finset ι) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ι) :
    0 ≤ bernoulliWeight S (fun _ => p) J :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => hp))
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hp1))

/-- Each new Bernoulli draw has at least half the one-step mass available
for a disjoint extension, uniformly in the earlier union. -/
theorem power_mass (S : Finset ι) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (b : ι → G) (g : G) (L : ℕ) {D θ : ℝ} (hD : 0 < D) (hθ : 0 ≤ θ)
    (hs : (S.card : ℝ) * θ ≤ D / 4) (hx : (L : ℝ) * D * θ ≤ 1 / 4)
    (hm : ∀ i ∈ S, (∑ J ∈ S.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
      bernoulliWeight S (fun _ => p) J) ≤ θ * mass S p b g) :
    (mass S p b g / 2) ^ L ≤ mass S (1 - (1-p)^L) b (g^L) := by
  let w := bernoulliWeight S (fun _ => p)
  let F := S.powerset.filter (fun J => (∏ i ∈ J, b i) = g)
  let win (j : ℕ) (X : Finset ι) : Prop :=
    (∏ i ∈ X, b i) = g ^ j ∧ (X.card : ℝ) ≤ (j : ℝ) * D
  let score (j : ℕ) (X : Finset ι) : ℝ := if win j X then 1 else 0
  let μ := mass S p b g
  have hn : 0 ≤ μ := Finset.sum_nonneg fun J _ => wpos S p hp hp1 J
  have step (j : ℕ) (hj : j < L) (X : Finset ι) (hX : X ⊆ S) :
      score j X * (μ / 2) ≤ avg S p (fun J => score (j+1) (X ∪ J)) := by
    have hnn (J : Finset ι) : 0 ≤ w J * score (j+1) (X ∪ J) :=
      mul_nonneg (wpos S p hp hp1 J) (by unfold score; split <;> simp)
    by_cases hw : win j X
    · rw [show score j X = 1 from if_pos hw, one_mul]
      have hcap : (X.card : ℝ) * θ ≤ 1 / 4 := by
        have hle : (j : ℝ) ≤ L := by exact_mod_cast hj.le
        exact (mul_le_mul_of_nonneg_right
          (hw.2.trans (mul_le_mul_of_nonneg_right hle hD.le)) hθ).trans hx
      have hh := disjoint_mass S X F w hX
        (fun J hJ => Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)
        (fun J _ => wpos S p hp hp1 J) hD hs hcap (by
          intro i hi
          rw [show F.filter (fun J => i ∈ J) =
                S.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g) by
            ext; simp [F, and_left_comm, and_comm, and_assoc]]
          exact hm i hi)
      refine le_trans hh ?_
      let U := F.filter (fun J => Disjoint X J ∧ (J.card : ℝ) ≤ D)
      have hsub : U ⊆ S.powerset := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      refine le_trans (b := ∑ J ∈ U, w J * score (j+1) (X ∪ J)) ?_
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => hnn J))
      refine Finset.sum_le_sum fun J hJ => ?_
      obtain ⟨hf, hd, hc⟩ := Finset.mem_filter.mp hJ
      have hg := (Finset.mem_filter.mp hf).2
      have hu : win (j+1) (X ∪ J) := by
        refine ⟨by rw [Finset.prod_union hd, hw.1, hg, pow_succ], ?_⟩
        rw [Finset.card_union_of_disjoint hd, Nat.cast_add, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        exact add_le_add hw.2 hc
      rw [show score (j+1) (X ∪ J) = 1 from if_pos hu, mul_one]
    · rw [show score j X = 0 from if_neg hw, zero_mul]
      exact Finset.sum_nonneg fun J _ => hnn J
  have hq (j : ℕ) : 0 ≤ 1 - (1-p)^j ∧ 1 - (1-p)^j ≤ 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self _ hp)),
     sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp1) _)⟩
  have lower (j : ℕ) (hj : j ≤ L) : (μ/2)^j ≤ avg S (1 - (1-p)^j) (score j) := by
    induction j with
    | zero => simp [avg_zero, score, win]
    | succ j ih =>
      have he : 1 - (1-p)^(j+1) = 1 - (1 - (1 - (1-p)^j)) * (1-p) := by
        rw [pow_succ, sub_sub_cancel]
      rw [he, ← avg_union, pow_succ]
      refine le_trans (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hj))
        (div_nonneg hn (by norm_num))) ?_
      have hc := avg_mono S (hq j).1 (hq j).2 (f := fun X => score j X * (μ/2))
        (g := fun X => avg S p (fun J => score (j+1) (X ∪ J))) (step j hj)
      simpa only [avg, Finset.sum_mul, mul_assoc] using hc
  refine le_trans (lower L le_rfl) ?_
  unfold avg mass
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun J _ => ?_
  have hw := wpos S _ (hq L).1 (hq L).2 J
  simp only [score, win]
  split_ifs with h h' h'
  · simp
  · exact (h' h.1).elim
  · simpa only [mul_zero] using hw
  · simp

end BPSW.OldIteration

#check @BPSW.OldIteration.power_mass
#print axioms BPSW.OldIteration.power_mass
