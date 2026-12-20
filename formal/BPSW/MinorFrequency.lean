import BPSW.MinorAgreement
import BPSW.MinorModel

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorFrequency


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorModel
open BPSW.MinorAgreement
variable (d : Data)

noncomputable def grids (W : Finset (Site d)) :=
  (grid (res d)).filter fun t => W ⊆ space d t

noncomputable def volume (W : Finset (Site d)) : ℝ :=
  ((grids d W).card:ℝ) / (res d:ℝ)^3

theorem split (z : Sample d) :
    freq d z = volume d (visitsOf d.r z) *
      ((((omegaSet d).filter (agree (visitsOf d.r z))).card:ℝ) / (omegaSet d).card) := by
  let W := visitsOf d.r z
  have e : jointCount (grid (res d) ×ˢ omegaSet d) (active d) W =
      (grids d W ×ˢ (omegaSet d).filter (agree W)).card := by
    unfold jointCount
    apply congrArg Finset.card
    ext g
    simp only [grids,Finset.mem_product,Finset.mem_filter,Finset.subset_iff,active,
      agree,forall_and]
    tauto
  unfold freq den volume
  rw [e,Finset.card_product,Nat.cast_mul,div_mul_div_comm]

theorem with_choice {z : Sample d} {w : Choice d} (hw : agree (visitsOf d.r z) w) :
    freq d z = volume d (visitsOf d.r z) * density (visitsOf d.r z) := by
  rw [split]
  exact congrArg (_ * ·) (MinorAgreement.fraction hw)

theorem without_choice {z : Sample d} (hw : ¬∃ w, agree (visitsOf d.r z) w) :
    freq d z = 0 := by
  have h : (omegaSet d).filter (agree (visitsOf d.r z)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun w ha => hw ⟨w,(Finset.mem_filter.mp ha).2⟩
  rw [split,h,Finset.card_empty,Nat.cast_zero,zero_div,mul_zero]

end BPSW.MinorFrequency

#check @BPSW.MinorFrequency.split
#check @BPSW.MinorFrequency.with_choice
#check @BPSW.MinorFrequency.without_choice
#print axioms BPSW.MinorFrequency.split
#print axioms BPSW.MinorFrequency.with_choice
#print axioms BPSW.MinorFrequency.without_choice
