import BPSW.SignedSlot
import BPSW.PageRoot
import BPSW.GramClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignedGoal


open Filter BPSW.BandFamily BPSW.BoxDyadic BPSW.ArcTask BPSW.SlotCut
open BPSW.StairGrid BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.TagChoice

def Slot : Prop := ∀ (s d : ℕ), 100 ≤ s → 8 ≤ d → ∀ᶠ m : ℕ in atTop,
  PageRoot.Good s m →
  let b := bits s m
  let w := W s m
  ∀ H A C : ℕ, 2^(b/d) ≤ H → H ≤ A → A < C → C ≤ 2*H → 2*H ≤ 2^b →
    SignedSlot.estimate b w H (Finset.Ioc A C) (ShiftTriangle.delta w (SlotPrice.C w))

def Minor : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ 1 ≤ J ∧ ∀ᶠ m : ℕ in atTop, PageRoot.Good s m →
        ∀ I P, Family J (bits s m) I P →
          SignalTransfer.allCells (fun b N Y _ _ => ArcTask.minor b N Y)
            s p (denom s r p) n e d m I P

theorem reduce (hsig : Slot) (hmin : Minor) : GramClosure.Bound := by
  filter_upwards [hmin,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  refine ⟨J,hJ,hpos,?_⟩
  have he := (hsig s d hs hd.2).and (hf.and ((PageWidth.eventual hs).and
    ((MarginScales.eventual hs hd.2).and
      ((StairExchange.grows hs).eventually (StairScale.eventual hd.2)))))
  apply ((PageRoot.frequent hs).and_eventually he).mono
  intro m hm I P hI i hi j hj y hy ha
  obtain ⟨hg,hs',hf',hw,hsc,ht⟩ := hm
  refine ⟨?_,hf' hg I P hI i hi j hj y hy ha⟩
  let b := bits s m
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  obtain ⟨_,_,hk,h1,h2⟩ := hsc
  obtain ⟨hq,_,_,_⟩ := ht h1 h2
  obtain ⟨hl,hac,hr,_,_,_,hx,hH,hV,_⟩ :=
    TagGeometry.bounds heven hk hq hi (Finset.mem_range.mp hj)
  have hv := (by positivity : 0 < (2:ℕ)^(b/d)).trans_le hV
  have hi' : 2^i ≤ 2^(b-1) := (Nat.le_mul_of_pos_right _ hv).trans hx
  have hb : 1 ≤ b := by omega
  have hh : 2*2^i ≤ (2:ℕ)^b := by
    refine (Nat.mul_le_mul_left 2 hi').trans_eq ?_
    rw [← pow_succ',Nat.sub_add_cancel hb]
  refine SignedSlot.reduce (by positivity) ?_ hw (hs' hg _ _ _ hH hl hac hr hh)
  intro u hu
  exact ((by positivity : (0:ℕ) < 2^i).trans_le hl).trans (Finset.mem_Ioc.mp hu).1

theorem not_correct_ss (hsig : Slot) (hmin : Minor) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  GramClosure.not_correct_ss (reduce hsig hmin)

end BPSW.SignedGoal

#check @BPSW.SignedGoal.reduce
#check @BPSW.SignedGoal.not_correct_ss
#print axioms BPSW.SignedGoal.reduce
#print axioms BPSW.SignedGoal.not_correct_ss
