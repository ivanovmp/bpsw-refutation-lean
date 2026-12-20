import BPSW.RareCount
import BPSW.RareExponent
import BPSW.ArcTags
import BPSW.ArcTask

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.RareDyad


open BPSW.BandFamily BPSW.BoxDyadic BPSW.BandGrid BPSW.SignalPhase BPSW.ArcTask
open BPSW.ArcGrid BPSW.PairTags BPSW.SignalBound
variable {s n K y : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

theorem bounds (hb : 32 ≤ bits s n) (hK : 1 ≤ K) (hg : K+2244 ≤ g K (bits s n))
    (h : Family K (bits s n) I P) (ha : (tags I P y).Nonempty) :
    bits s n ≤ y^10 ∧ y^4 ≤ bits s n := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨f,hf,_⟩ := Finset.mem_image.mp ha
  have he := (Finset.mem_filter.mp hf).2
  obtain ⟨_,_,hl,hu⟩ := TagRange.bounds (by omega : 0 < bits s n) (by omega) h hK f
  rw [he] at hl hu
  exact ⟨hl,(SlotCut.root _ _ _).mp (by omega)⟩

theorem count {G q : ℕ} [NeZero G] [NeZero q]
    (hb : 32 ≤ bits s n) (hK : 1 ≤ K) (hg : K+2244 ≤ g K (bits s n))
    (h : Family K (bits s n) I P) (r : ℤ) (z : ZMod q) :
    let b := bits s n
    (rare b (freq (degree b)) (short G r (period b) (2^y) (tags I P y) z)).card ≤
      2^RareExponent.E b y K := by
  intro b
  have ht := ArcTags.bounds (y := y) (by omega : 0 < bits s n) hK hg h
  have hp (i : ℕ) (hi : i ∈ I) (p : ℕ) (hp : p ∈ P i) : p.Prime :=
    (Finset.mem_filter.mp (h.band i hi hp)).2
  exact (RareCount.bound (G := G) (A := tags I P y) (y := y) (I := I) (U := P)
    (Finset.Subset.refl _) h.card hp (fun a ha => ⟨(ht a ha).2.1,(ht a ha).2.2.1⟩)
    hb rfl rfl rfl rfl rfl r z).trans (RareExponent.bound rfl rfl)

end BPSW.RareDyad

#check @BPSW.RareDyad.bounds
#check @BPSW.RareDyad.count
#print axioms BPSW.RareDyad.bounds
#print axioms BPSW.RareDyad.count
