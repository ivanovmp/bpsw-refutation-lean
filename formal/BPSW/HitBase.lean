import BPSW.WordProject
import BPSW.HitCut

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.HitMoment BPSW.HitSpread BPSW.MasterBernoulli
open BPSW.MasterAverage BPSW.JointBernoulli
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum

namespace BPSW.HitBase

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

def event (I : Finset ι) (e : ℝ) (other : Finset ℕ → Prop) (a : Finset β) :=
  (other (high l a) ∧ (high l a).card ≤ P.k) ∧
    HitRisk.good I P.labels P.D (I.card * P.ρ) e a

theorem first {α : Type*} (S : Finset α) (p : α → ℝ) :
    expectation S p (fun s => (s.card : ℝ)) = ∑ i ∈ S, p i := by
  have hh := MasterThinning.sum_card_inter_eq S S p
  rw [Finset.inter_self] at hh
  refine Eq.trans ?_ hh
  exact Finset.sum_congr rfl fun s hs => by rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hs)]

theorem size (other : Finset ℕ → Prop) :
    chance l.S (fun i => P.p (l.tag i)) other -
      (∑ i ∈ l.S, P.p (l.tag i)) / (P.k + 1 : ℝ) ≤
      chance M P.p (fun a => other (high l a) ∧ (high l a).card ≤ P.k) := by
  let p := fun i => P.p (l.tag i)
  have he : expectation l.S p (fun s => (s.card : ℝ)) = ∑ i ∈ l.S, p i := first l.S p
  rw [WordProject.chance_high l P.p (fun s => other s ∧ s.card ≤ P.k)]
  change chance l.S p other - (∑ i ∈ l.S, p i) / (P.k + 1 : ℝ) ≤ _
  rw [← he]
  refine HitRisk.restrict (fun i hi => P.prob _ (l.mem i hi)) other
    (fun s => s.card ≤ P.k) _ (fun _ _ => Nat.cast_nonneg _) (by positivity) ?_
  intro s _ h
  have hh : s.card < P.k + 1 := by exact_mod_cast h
  exact Nat.le_of_lt_succ hh

theorem mass (I : Finset ι) (other : Finset ℕ → Prop)
    (h : ∀ i ∈ I, P.labels i ⊆ M)
    (hm : ∀ i ∈ I, (∏ r ∈ P.labels i, P.p r) = P.ρ)
    {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t)
    (hs : t ≤ e^2) (hd : t ≤ e * (P.D + 1 : ℝ)) :
    chance l.S (fun i => P.p (l.tag i)) other -
      (∑ i ∈ l.S, P.p (l.tag i)) / (P.k + 1 : ℝ) -
      2 * spread M P.labels I P.p / t ≤ chance M P.p (event P I e other) := by
  have hh : (∑ i ∈ I, ∏ r ∈ P.labels i, P.p r) = I.card * P.ρ := by
    rw [Finset.sum_congr rfl hm,Finset.sum_const,nsmul_eq_mul]
  exact (sub_le_sub (size P other) le_rfl).trans
    (HitRisk.mass P.prob I P.labels h hh P.D he ht hs hd _)

end BPSW.HitBase

#check @BPSW.HitBase.first
#check @BPSW.HitBase.size
#check @BPSW.HitBase.mass
#print axioms BPSW.HitBase.first
#print axioms BPSW.HitBase.size
#print axioms BPSW.HitBase.mass
