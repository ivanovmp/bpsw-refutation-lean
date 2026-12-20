import BPSW.ArcGate
import BPSW.ArcOrtho
import BPSW.PairDet

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcSplit


open BPSW.ArcGate BPSW.ArcOrtho
variable {G : ℕ} [NeZero G] {a b M N Y : ℕ}

noncomputable def entry (U : Finset (ZMod G)) (Y a b M N : ℕ) :=
  if |t a b M N| ≤ (Y:ℤ) then kernel U (phase a b M N : ZMod G) else 0

theorem entry_eq (U : Finset (ZMod G)) (ha : Y ≤ a ∧ a < 2*Y) (hb : Y ≤ b ∧ b < 2*Y)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hG : 2*Y < G) :
    entry U Y a b M N + entry (Finset.univ \ U) Y a b M N =
      if b*(M-1) = a*(N-1) then 1 else 0 := by
  simp only [entry,determinant_iff ha hb hM hN hG]
  by_cases ht : |t a b M N| ≤ (Y:ℤ)
  · simp only [ht,true_and,ite_true,ArcOrtho.split]
  simp [ht]

theorem norm_entry (U : Finset (ZMod G)) (Y a b M N : ℕ) :
    ‖entry U Y a b M N‖ ≤ (U.card:ℝ)/G := by
  unfold entry
  split
  · exact norm_bound _ _
  rw [norm_zero]
  positivity

noncomputable def value (U : Finset (ZMod G)) (Y : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ)
    (a b : ℕ) : ℂ :=
  ∑ u ∈ S, ∑ v ∈ T, ∑ r ∈ S, ∑ s ∈ T,
    entry U Y a b (u*v) (r*s) * (↑((D u*B v)*(D r*B s)):ℂ)

theorem split {S T : Finset ℕ} (U : Finset (ZMod G)) (D B : ℕ → ℝ)
    (ha : Y ≤ a ∧ a < 2*Y) (hb : Y ≤ b ∧ b < 2*Y)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (hG : 2*Y < G) :
    value U Y S T D B a b + value (Finset.univ \ U) Y S T D B a b =
      (PairDet.value S T D B a b : ℂ) := by
  simp only [value,PairDet.value,Complex.ofReal_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
  rw [← add_mul,entry_eq U ha hb (h u hu v hv) (h r hr s hs) hG]
  split <;> simp

end BPSW.ArcSplit

#check @BPSW.ArcSplit.entry_eq
#check @BPSW.ArcSplit.norm_entry
#check @BPSW.ArcSplit.split
#print axioms BPSW.ArcSplit.entry_eq
#print axioms BPSW.ArcSplit.norm_entry
#print axioms BPSW.ArcSplit.split
