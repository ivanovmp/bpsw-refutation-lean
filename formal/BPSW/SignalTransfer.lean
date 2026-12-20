import BPSW.SignalNeed
import BPSW.ArcTransfer

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalTransfer





open Filter BPSW.TagChoice




open BPSW.BandFamily BPSW.BandGrid BPSW.BoxDyadic BPSW.SlotCut BPSW.MassData BPSW.MassBox
open BPSW.StairGrid BPSW.PairTags BPSW.StairPartition BPSW.StairExchange

def allCells (F : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ → Finset ℕ → Finset ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop) (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  let b := bits s m
  let Q : ℕ := 2^q b
  let D := ShiftTriangle.delta (W s m) (SlotPrice.C (W s m))
  let B := FreezeFixed.beta (N s m) p R (W s m) n e
  ∀ i ∈ indices b (b/d), ∀ j ∈ Finset.range Q, ∀ y ∈ Finset.range b,
    (tags I P y).Nonempty →
    F b (N s m) (2^y) (2^i) (N s m/edge (2^i) Q j) (tags I P y) (strip (2^i) Q j)
      (Finset.Ioc (N s m/edge (2^i) Q j) (2*N s m/edge (2^i) Q (j+1))) D B

def Data (b N Y H V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ArcData.Cell b (2*N) Y (H*V) A S T D B ∧
  ∃ a ∈ A, 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p

abbrev Input := allCells SignalNeed.request

variable {s d K R : ℕ}

theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      allCells Data s p R n e d m I P := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((n:ℝ)*FreezeSum.C n R e)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows K (K+2244)),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+197)), MarkScale.eventual hs hd]
    with m hc hm hsc hg ht hm'
  intro I P h i hi' j hj y hy hA
  let b := bits s m
  let k := bits s m / d
  let X := N s m
  let Q : ℕ := 2^q b
  let a := edge (2^i) Q j
  let c := edge (2^i) Q (j+1)
  let V := X / a
  let S := strip (2^i) Q j
  let T := Finset.Ioc V (2*X/c)
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  have hb : 197 ≤ b := by omega
  obtain ⟨hw,ha,hk,h1,h2⟩ := hm
  obtain ⟨hq,_,_,_⟩ := hsc h1 h2
  obtain ⟨hl,hac,hr,_,hB,hlo,hv,_,_,hx⟩ :=
    TagGeometry.bounds heven hk hq hi' (Finset.mem_range.mp hj)
  have hk2 : 2 ≤ k := by
    have hu : 1 ≤ index s m := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      rw [h0,pow_zero] at hw
      omega
    omega
  have hn : 2 ≤ X := hc.1
  have hn' : 2*X = 2^b := by
    change 2*2^(b-1) = 2^b
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hs' : S ⊆ Finset.Icc 1 (2*2^i) := by
    intro u hu
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hr⟩
  have ht' : T ⊆ Finset.Icc 1 (2*V) := by
    intro v hv'
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hv'
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl',hu'.trans hB⟩
  have hu (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv' : v ∈ T) : X < u*v ∧ u*v ≤ 2*X := by
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    obtain ⟨h3,h4⟩ := StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl)
      hac hl' hu' hv'
    exact ⟨h3,h4⟩
  have htgs := ArcTags.bounds (y := y) (by omega : 0 < bits s m) hK hg h
  have hb' : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2 :=
    hb₀.le.trans (by exact_mod_cast (show b₀ ≤ b^2 by nlinarith only [ht]))
  have hlow : X ≤ 2*(2^i * V) := by rw [← mul_assoc]; exact hlo
  have hd' := ArcInstance.build (p := p) (A := tags I P y) hb hn' hk2 hn hR
    hm'.2.2.2.2.2.2 hb' (by omega : 0 < 2^i*V) hv hlow hx hs' ht' hu
    (by positivity : 0 < (2:ℕ)^y) (fun a ha => ⟨(htgs a ha).2.1,(htgs a ha).2.2.1⟩)
    (fun a ha q hq hdv => ((htgs a ha).2.2.2 q hq hdv).2)
  obtain ⟨a,ha⟩ := hA
  exact ⟨hd',a,ha,(htgs a ha).1,fun q hq hdv => ((htgs a ha).2.2.2 q hq hdv).1⟩

theorem reduce (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Input s p R n e d m I P → ArcTransfer.Input s p R n e d m I P := by
  filter_upwards [eventual hs hd hK hR p n e,
    (StairExchange.grows hs).eventually (eventually_ge_atTop 32)] with m h hb
  intro I P hI he i hi j hj y hy hA
  obtain ⟨hc,ha⟩ := h I P hI i hi j hj y hy hA
  exact SignalNeed.reduce hc hb (Finset.mem_range.mp hy) ha (he i hi j hj y hy hA)

end BPSW.SignalTransfer

#check @BPSW.SignalTransfer.eventual
#check @BPSW.SignalTransfer.reduce
#print axioms BPSW.SignalTransfer.eventual
#print axioms BPSW.SignalTransfer.reduce
