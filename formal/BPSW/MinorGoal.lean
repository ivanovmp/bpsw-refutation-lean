import BPSW.MinorCell
import BPSW.MomentClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorGoal


open Filter BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic
open BPSW.SlotCut BPSW.MinorCell BPSW.StairGrid BPSW.PairTags BPSW.StairPartition

def Bound (J : ℕ) : Prop := ∀ d : ℕ, 8 ≤ d → ∀ᶠ b : ℕ in atTop, Test J b (b/d)

variable {s d J R : ℕ}

theorem all (h : Bound J) (hs : 100 ≤ s) (hd : 8 ≤ d) (hJ : 1 ≤ J) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
      SignalTransfer.allCells (fun b N Y _ _ => ArcTask.minor b N Y) s p R n e d m I P := by
  filter_upwards [SignalTransfer.eventual hs hd hJ hR p n e,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows J (max (J+3) 32)),
    (StairExchange.grows hs).eventually (h d hd)] with m hcell hm hsc hg ht
  intro I P hf i hi j hj y hy ha
  have hc := (hcell I P hf i hi j hj y hy ha).1
  let b := bits s m
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  obtain ⟨_,hv,hk,h1,h2⟩ := hm
  obtain ⟨hq,_,_,_⟩ := hsc h1 h2
  obtain ⟨hl,_,hr,_,hB,hlo,hhi,hH,hV,hsep⟩ :=
    TagGeometry.bounds heven hk hq hi (Finset.mem_range.mp hj)
  have he : b ≤ y^10 ∧ y+3 ≤ index s m := by
    obtain ⟨z,hz⟩ := ha
    obtain ⟨f,hf',_⟩ := Finset.mem_image.mp hz
    rw [← (Finset.mem_filter.mp hf').2]
    exact (TagRange.bounds hc.hb hg hf hJ f).2.2
  have hvl := (SlotCut.root s m (index s m)).mp le_rfl
  have hvu : b < (index s m + 1)^4 := lt_of_not_ge fun hn =>
    (Nat.not_succ_le_self _) ((SlotCut.root s m _).mpr hn)
  refine orient ht hf ha hc.hx hvl hvu he.1 he.2 (by omega) hH hV hsep hlo hhi ?_ ?_ ?_ hc.hd ?_ ?_
  · intro u hu
    obtain ⟨h3,h4⟩ := Finset.mem_Ioc.mp hu
    exact Finset.mem_Ioc.mpr ⟨hl.trans_lt h3,h4.trans hr⟩
  · intro u hu
    obtain ⟨h3,h4⟩ := Finset.mem_Ioc.mp hu
    exact Finset.mem_Ioc.mpr ⟨h3,h4.trans hB⟩
  · intro u hu z hz
    obtain ⟨h3,h4⟩ := Finset.mem_Ioc.mp hu
    exact StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl)
      (h3.trans_le h4) h3 h4 hz
  · intro u hu hdu _ hq'
    exact PairRough.delta_coprime ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1) hdu hq'
  intro u hu hdu _ hq'
  exact PairRough.beta_coprime ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1) hdu hq'

theorem minor (h : Bound J) (hj : Even J) (hJ : 1 ≤ J) : SignedGoal.Minor := by
  filter_upwards [eventually_ge_atTop 100] with s hs
  intro r p c n e _
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply (eventually_ge_atTop 8).frequently.mono
  intro d hd
  refine ⟨J,hj,hJ,?_⟩
  filter_upwards [all h hs hd hJ hr p n e] with m hm
  exact fun _ => hm

theorem not_correct_ss (h : Bound J) (hj : Even J) (hJ : 1 ≤ J) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MomentClosure.not_correct_ss (minor h hj hJ)

end BPSW.MinorGoal

#check @BPSW.MinorGoal.all
#check @BPSW.MinorGoal.minor
#check @BPSW.MinorGoal.not_correct_ss
#print axioms BPSW.MinorGoal.all
#print axioms BPSW.MinorGoal.minor
#print axioms BPSW.MinorGoal.not_correct_ss
