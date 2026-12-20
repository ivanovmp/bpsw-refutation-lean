import BPSW.MinorAgreement
import BPSW.MinorModel

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorRealEvent


open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorModel
open BPSW.MinorAgreement BPSW.MinorEnvironment BPSW.MinorVisitedPrimes
open BPSW.MinorRoot BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorNormal
open BPSW.MinorPlace BPSW.MinorPower

def zone (d : Data) (g : Root) (a : Site d) :=
  let x := (act g a.2).1
  let v := (act g a.2).2
  (U d:ℤ) ≤ x ∧ x ≤ ↑(16*U d:ℕ) ∧
  (d.V:ℤ) < v ∧ v ≤ ↑(2*d.V:ℕ) ∧
  ↑(total a.1 * d.L:ℕ) < x ∧ x ≤ ↑(total a.1 * (2*d.L):ℕ) ∧
  MinorAngular.check 8000 d.b d.y g.2.1 g.2.2 a.1 a.2

noncomputable def realSet (d : Data) (g : Root) :=
  nodes 8000 d.b d.y d.L d.V (Z d) (U d) g d.I d.P (width d.b)

noncomputable def complete (d : Data) (g : Root) := actual d.I d.P g.1 (c g)

theorem limits (d : Data) : 0 < U d ∧ 0 < d.V := by
  obtain ⟨_,_,hl,hv⟩ := MinorCount.limits d.box
  have hp : 0 < d.L := lt_of_lt_of_le (by positivity) hl
  exact ⟨by unfold U; positivity,hv⟩

variable {d : Data} {g : Root}
theorem mem (hg : g ∈ roots (U d) d.V) {a : Site d}
    (ha : a ∈ base d.I d.P (width d.b+1) (Z d)) :
    a ∈ realSet d g ↔ zone d g a ∧ observed a (complete d g) := by
  obtain ⟨hb,hu,hz⟩ := Finset.mem_filter.mp ha
  have hc := row_primitive (limits d).1 (limits d).2 hg
  unfold complete
  rw [observed_iff d.hf (le_trans (by decide : 1 ≤ 244) d.hg) hu hz hc]
  simp only [realSet,nodes,places,Finset.mem_filter,hb,hu,hz,true_and,zone,act]
  tauto

private theorem subset {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α}
    {f : α → Prop} {k : ℕ} {z : MinorWord.Word β k × MinorWord.Word β k}
    (h : z ∈ MinorPinned.pinned E R s t f k) : MinorVisits.visits s t z ⊆ E := by
  rw [MinorVisits.restrict (Finset.Subset.refl E)] at h
  exact (Finset.mem_filter.mp h).2

theorem points {z : Sample d} (hz : z ∈ samples d) :
    visitsOf d.r z ⊆ base d.I d.P (width d.b+1) (Z d) :=
  subset (E:=base d.I d.P (width d.b+1) (Z d)) (R:=edges d)
    (s:=MinorLabel.source d.r) (t:=MinorLabel.target d.r) (f:=finish) (z:=z) hz

theorem both (hg : g ∈ roots (U d) d.V) {W : Finset (Site d)}
    (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) :
    W ⊆ realSet d g ↔ (∀ a ∈ W, zone d g a) ∧ agree W (complete d g) := by
  constructor
  · intro h
    exact ⟨fun a ha => ((mem hg (hw ha)).mp (h ha)).1,
      fun a ha => ((mem hg (hw ha)).mp (h ha)).2⟩
  rintro ⟨h,k⟩ a ha
  exact (mem hg (hw ha)).mpr ⟨h a ha,k a ha⟩

end BPSW.MinorRealEvent

#check @BPSW.MinorRealEvent.limits
#check @BPSW.MinorRealEvent.mem
#check @BPSW.MinorRealEvent.points
#check @BPSW.MinorRealEvent.both
#print axioms BPSW.MinorRealEvent.limits
#print axioms BPSW.MinorRealEvent.mem
#print axioms BPSW.MinorRealEvent.points
#print axioms BPSW.MinorRealEvent.both
