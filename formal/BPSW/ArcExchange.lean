import BPSW.ArcCell
import BPSW.PairExchange

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcExchange

open Filter BPSW.TagChoice




open BPSW.BandFamily BPSW.BandGrid BPSW.BoxDyadic BPSW.SlotCut BPSW.MassData BPSW.MassBox
open BPSW.StairGrid BPSW.PairTags BPSW.StairPartition BPSW.StairExchange

def Input (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  let b := bits s m
  let Q : ℕ := 2^q b
  let D := ShiftTriangle.delta (W s m) (SlotPrice.C (W s m))
  let B := FreezeFixed.beta (N s m) p R (W s m) n e
  ∀ i ∈ indices b (b/d), ∀ j ∈ Finset.range Q, ∀ y ∈ Finset.range b,
    (tags I P y).Nonempty →
    ArcCell.request b (N s m) (2^y) (tags I P y) (strip (2^i) Q j)
      (Finset.Ioc (N s m/edge (2^i) Q j) (2*N s m/edge (2^i) Q (j+1))) D B

variable {s d K R : ℕ}

theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (K : ℕ) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Input s p R n e d m I P → PairExchange.Target s p R n e d m I P := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((n:ℝ)*FreezeSum.C n R e)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows K (K+2244)),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+197)), MarkScale.eventual hs hd]
    with m hc hm hsc hg ht hm'
  intro I P h he i hi' j hj y hy hA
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
  obtain ⟨hl,hac,hr,_,hB,_,hv,_,_,hx⟩ :=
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
  have hu (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv' : v ∈ T) : 1 < u*v ∧ u*v ≤ 2*X := by
    obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp hu
    obtain ⟨h3,h4⟩ := StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl)
      hac hl' hu' hv'
    exact ⟨lt_trans hn h3,h4⟩
  have htags (a : ℕ) (ha : a ∈ tags I P y) : 2^y ≤ a ∧ a < 2*2^y ∧
      ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p := by
    obtain ⟨_,hl',hu',_⟩ := PairTags.bounds h (by omega) y a ha
    refine ⟨hl',hu',?_⟩
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ha
    intro q hq' hd'
    obtain ⟨i',_,hi⟩ := (hq'.prime.dvd_finsetProd_iff (fun j => (f j).val)).mp hd'
    have hm1 := Finset.mem_filter.mp (h.band _ i'.property (f i').property)
    rw [((Nat.dvd_prime hm1.2).mp hi).resolve_left hq'.ne_one]
    exact (BandSize.lower (K := K) (b := bits s m) (C := 224) (by omega) i').2.trans_lt
      (Finset.mem_Ioc.mp hm1.1).1
  refine ArcCell.bound (by omega : 32 ≤ b) hn' (by positivity) hk2 htags hs' ht' hv hx ?_
    hu (he i hi' j hj y hy hA)
  · intro u h3 v h4
    have hu' := (Finset.mem_Icc.mp (hs' h3)).1
    have hv' := (Finset.mem_Icc.mp (ht' h4)).1
    have hm1 := (hu u h3 v h4).2
    have hd' := PairRough.delta_bound (N := X) (w := W s m)
      (Finset.mem_Icc.mpr ⟨hu',(Nat.le_mul_of_pos_right _ hv').trans hm1⟩)
      hm'.2.2.2.2.2.2 hb
    have hb' : (n:ℝ)*FreezeSum.C n R e ≤ (b:ℝ)^2 :=
      hb₀.le.trans (by exact_mod_cast (show b₀ ≤ b^2 by nlinarith only [ht]))
    have he' := PairRough.beta_bound (p := p) (w := W s m) hn hR
      (Finset.mem_Icc.mpr ⟨hv',(Nat.le_mul_of_pos_left _ hu').trans hm1⟩) hb'
    rw [abs_mul]
    exact (mul_le_mul hd' he' (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

end BPSW.ArcExchange

#check @BPSW.ArcExchange.eventual
#print axioms BPSW.ArcExchange.eventual
