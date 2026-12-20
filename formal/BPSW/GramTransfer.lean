import BPSW.GramSupply
import BPSW.SignalTransfer

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramTransfer


open Filter BPSW.BandFamily BPSW.BoxDyadic BPSW.SignalPhase BPSW.ArcTask
open BPSW.ArcGrid BPSW.PairTags BPSW.SignalBound BPSW.ArcNodes
open BPSW.TagChoice BPSW.StairGrid BPSW.SlotCut BPSW.MassData BPSW.MassBox

def signed (b Y H : ℕ) (A S : Finset ℕ) (D : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (c : ℕ), (q,c) ∈ centers (b^64) →
    ∀ r ∈ offsets (width (modulus b) (b^64) Y), ∀ z x : ZMod q,
    let E := rare b (freq (degree b)) (short (modulus b) r (period b) Y A z)
    ∀ k ∈ E, ‖left (period b) H S D x k‖ ≤ 1/(b:ℝ)^240

def request (b N Y H _V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  signed b Y H A S D ∧ ArcTask.minor b N Y A S T D B

abbrev Input := SignalTransfer.allCells request

theorem reduce {s d K R : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Input s p R n e d m I P → SignalTransfer.Input s p R n e d m I P := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((n:ℝ)*FreezeSum.C n R e)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+197)),
    GramSupply.eventual hs hd hK] with m hc hm hsc ht hg
  intro I P hI h i hi j hj y hy ha
  obtain ⟨hleft,hmn⟩ := h i hi j hj y hy ha
  refine ⟨?_,hmn⟩
  intro q hq c hqc r hr z x
  refine ⟨hleft q c hqc r hr z x,?_⟩
  let b := bits s m
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  obtain ⟨_,_,hk,h1,h2⟩ := hm
  obtain ⟨hq',_,_,_⟩ := hsc h1 h2
  obtain ⟨_,_,_,_,hB,_,_,_,hv,_⟩ :=
    TagGeometry.bounds heven hk hq' hi (Finset.mem_range.mp hj)
  have hn : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2 :=
    hb₀.le.trans (by exact_mod_cast (show b₀ ≤ b^2 by nlinarith only [ht]))
  refine hg I P hI y ha _ hv _ ?_ _ ?_ _ q r c z x
  · intro v h
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp h
    exact Finset.mem_Ioc.mpr ⟨h₁,h₂.trans hB⟩
  · intro v h
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp h
    exact PairRough.beta_bound hc.1 hR
      (Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt h₁,h₂.trans (Nat.div_le_self _ _)⟩) hn

end BPSW.GramTransfer

#check @BPSW.GramTransfer.reduce
#print axioms BPSW.GramTransfer.reduce
