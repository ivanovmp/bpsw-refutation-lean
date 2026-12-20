import BPSW.MinorMidpoint
import BPSW.MinorIdealMean

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorModel


open BPSW.MinorCase BPSW.MinorTarget BPSW.MinorPlace BPSW.MinorEnvironment
open BPSW.MinorTemplate BPSW.MinorArray BPSW.MinorPower BPSW.MinorMidpoint
open BPSW.MinorNormal BPSW.MinorLabel BPSW.MinorIdealSum BPSW.PairTags

noncomputable def omegaSet (d : Data) : Finset (Choice d) := Finset.univ

noncomputable def den (d : Data) : ℝ := (res d:ℝ)^3*(omegaSet d).card

noncomputable def freq (d : Data) (z : Sample d) : ℝ :=
  (jointCount (grid (res d) ×ˢ omegaSet d) (active d) (visitsOf d.r z) : ℝ) / den d

noncomputable def edges (d : Data) : Finset (Arrow d.I d.P (width d.b)) :=
  arrows d.r (tags d.I d.P d.y) (2^d.y) d.i (clip (Z d))

noncomputable def output (d : Data) (g : Point × Choice d) : ℝ :=
  power (active d g) (edges d) (source d.r) (target d.r) finish
    (factor d.b (2^d.y) d.i) (MinorFactor.mass d.I d.P (width d.b+1)) (l d+1)

def Energy (d : Data) :=
  ∀ t ∈ grid (res d), (∑ w ∈ omegaSet d, output d (t,w)) * (d.b:ℝ)^(26*n d.b) ≤
    (omegaSet d).card

def Accuracy (d : Data) := ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ Close d κ (freq d)

theorem mean (d : Data) :
    (∑ z ∈ samples d, (freq d z:ℂ)*amp d.b d.y d.i z) =
      (((∑ g ∈ grid (res d) ×ˢ omegaSet d, output d g) / den d : ℝ) : ℂ) := by
  exact MinorIdealMean.average (grid (res d) ×ˢ omegaSet d) (active d)
    (fun g _ => MinorMidpoint.sub d g) (edges d) (source d.r) (target d.r) finish
    (l d) (factor d.b (2^d.y) d.i) (MinorFactor.mass d.I d.P (width d.b+1)) (den d)

theorem small (d : Data) (he : Energy d) : Small d (freq d) := by
  have hw : 0 ≤ MinorFactor.mass d.I d.P (width d.b+1) :=
    div_nonneg zero_le_one (pow_nonneg (zero_le_one.trans (MinorVertex.one_le d.hf)) _)
  have hf (g : Point × Choice d) : 0 ≤ output d g := MinorAction.nonneg hw _ _
  unfold MinorCase.Small
  rw [mean]
  exact MinorIdealMean.small _ (omegaSet d) (output d)
    (by unfold res; positivity : 0 < (res d:ℝ)^3)
    ⟨fun _ => 0,Finset.mem_univ _⟩ (MinorMidpoint.card _) (fun g _ => hf g) he

theorem not_correct_ss (ha : ∀ d, Accuracy d) (he : ∀ d, Energy d) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  apply MinorCase.not_correct_ss
  intro d
  obtain ⟨κ,h0,h1,hc⟩ := ha d
  exact ⟨κ,h0,h1,freq d,hc,small d (he d)⟩

end BPSW.MinorModel

#check @BPSW.MinorModel.mean
#check @BPSW.MinorModel.small
#check @BPSW.MinorModel.not_correct_ss
#print axioms BPSW.MinorModel.mean
#print axioms BPSW.MinorModel.small
#print axioms BPSW.MinorModel.not_correct_ss
