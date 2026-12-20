import BPSW.BalanceInput
import BPSW.BalanceLocal
import BPSW.BalanceScale
import BPSW.BalancePoly
import BPSW.PerronScale
import BPSW.SignedGoal

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.BalanceSlot


open Filter DirichletCharacter BPSW.SlotCut BPSW.BoxDyadic BPSW.BalancePack BPSW.BalancePoly
open BPSW.TwistTarget BPSW.PerronTime

theorem slot (hband : Band) : SignedGoal.Slot := by
  intro s d hs hd
  let D := 10000*d
  have hD : 1 ≤ D := by unfold D; omega
  have ht := StairExchange.grows hs
  filter_upwards [hband s D hs hD,ht.eventually (PerronScale.eventual hd),
    ht.eventually PerronTime.eventual,ht.eventually BalanceMass.eventual,
    BalanceScale.eventual hs hd] with m hc hscale htime hrad hsize
  intro hgood
  let b := bits s m
  let w := W s m
  let v := index s m
  obtain ⟨hb,hδ,hδ',hH⟩ := hscale
  have hd₀ : 0 ≤ TwistPrice.width D b := (by positivity : 0 ≤ 1/(b:ℝ)).trans hδ
  obtain ⟨r,hr,hw,hv,hfee,hlog,hlevel⟩ := hsize
  have hb₀ : v^4 ≤ b := (SlotCut.root s m _).mp le_rfl
  obtain ⟨a,ha,he⟩ := ShortSieve.uniform w (by omega) (PrimeMask.mask 1 w)
    (PrimeMask.prime 1 w) (fun _ hi => (PrimeMask.mem.mp hi).2.1) r hr
    PrimeModel.inv (fun _ hi => PrimeMask.limits hi)
  have h₁ : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    eq_one_iff_conductor_eq_one.mp rfl
  have hp := BalancePoly.poly a h₁ ha hw hv hb₀ rfl hd₀ hlog
  have hvb := (BalanceMoments.bounds a hv hb₀ rfl).1
  intro _ _ H A C hlow hha hac hch htop q hq hqb _ χ hχ k hk
  obtain ⟨hl,hh⟩ := hH H hlow
  obtain ⟨hwH,hm⟩ := hlevel H hlow
  have hA := BalancePoly.poly a hχ ha hw hv hb₀ rfl hd₀ hlog
  obtain ⟨hi,hsum⟩ := BalanceInput.input hb hδ hrad (nonneg a ha)
    hp (expands a _) hχ hA (expands a χ) (time b k)
  have he₀ : 0 ≤ ShortTail.fee r := by unfold ShortTail.fee; positivity
  have hdata := BalanceLocal.data a hb hw ha he he₀ hfee htop hvb hm hi hsum
  have hbox := BalanceStrip.box hb (hc hgood) hqb hχ hA hδ (htime k hk)
  exact PerronReplace.bound (g:=smooth a) (δ:=TwistPrice.width D b)
    (B:=fun z => BalanceStrip.series χ (BalancePoly.A a χ) (z-time b k*Complex.I))
    ⟨hdata,hbox,hb,Nat.zero_lt_of_lt hwH,htop,hδ,hδ',hl⟩ hh hwH hha hac hch

theorem not_correct_ss (h : Wide) (hm : SignedGoal.Minor) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  SignedGoal.not_correct_ss (slot (band h)) hm

end BPSW.BalanceSlot

#check @BPSW.BalanceSlot.slot
#check @BPSW.BalanceSlot.not_correct_ss
#print axioms BPSW.BalanceSlot.slot
#print axioms BPSW.BalanceSlot.not_correct_ss
