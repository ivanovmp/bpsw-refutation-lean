import BPSW.MinorInitial
import BPSW.MinorAccuracy
import BPSW.MinorDecay

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorNetwork


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit

abbrev Edge (d : Data) := Arrow d.I d.P (width d.b)
noncomputable def graph (d : Data) (t : Point) : Network (Site d) (Edge d) (Choice d) :=
  ⟨space d t,edges d,source d.r,target d.r,factor d.b (2^d.y) d.i,finish,observed⟩
noncomputable def wt (d : Data) := MinorFactor.mass d.I d.P (width d.b+1)

def Step (d : Data) :=
  ∀ t ∈ grid (res d), ∀ j < l d+1, MinorDecay.Split (graph d t) d.b
    (vec (graph d t) (j+1)) (vec (graph d t) j)

theorem output_eq (d : Data) (t : Point) :
    (∑ w ∈ omegaSet d, output d (t,w)) =
      wt d * MinorOrbit.size (graph d t) (vec (graph d t) (l d+1)) :=
  MinorOrbit.norm (graph d t) (l d+1) (wt d)

theorem initial_eq (d : Data) (t : Point) :
    wt d * MinorOrbit.size (graph d t) (vec (graph d t) 0) ≤ ((omegaSet d).card:ℝ) := by
  rw [← MinorOrbit.norm]
  exact MinorInitial.bound d t

theorem energy {d : Data} (h : Step d) : Energy d := by
  intro t ht
  have hb : 2 ≤ d.b := le_trans (by decide) d.hb
  have he := MinorDecay.iterate (graph d t) hb (h t ht)
  have hw : 0 ≤ wt d := by
    have hh := (MinorVertex.one_le d.hf)
    have hpos := zero_lt_one.trans_le hh
    unfold wt MinorFactor.mass
    positivity
  rw [output_eq,(len d).2,← mul_assoc 26 2,mul_assoc (wt d)]
  exact (mul_le_mul_of_nonneg_left he hw).trans (initial_eq d t)

theorem not_correct_ss (h : ∀ d, Step d) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorAccuracy.not_correct_ss fun d => energy (h d)

end BPSW.MinorNetwork

#check @BPSW.MinorNetwork.output_eq
#check @BPSW.MinorNetwork.initial_eq
#check @BPSW.MinorNetwork.energy
#check @BPSW.MinorNetwork.not_correct_ss
#print axioms BPSW.MinorNetwork.output_eq
#print axioms BPSW.MinorNetwork.initial_eq
#print axioms BPSW.MinorNetwork.energy
#print axioms BPSW.MinorNetwork.not_correct_ss
