import BPSW.TagStair
import BPSW.BandSelector
import BPSW.BandReduce

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagExchange


open BPSW.BandFamily BPSW.TagChoice BPSW.TagStair BPSW.BoxDyadic BPSW.SlotCut
open BPSW.MassBox BPSW.MassData BPSW.SlotCenter BPSW.MarkExchange

def Square (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) :=
  Cells (N s m) (bits s m) (bits s m/d) (2^StairExchange.q (bits s m)) I P
    (ShiftTriangle.delta (W s m) (SlotPrice.C (W s m))) (FreezeFixed.beta (N s m) p R (W s m) n e)

variable {s d p R n K : ℕ} {e : ℝ}

theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (K p R n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Square s p R n e d m I P → |value s p R n e d m I P| ≤ center s m / 512 := by
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt (4096*ratio s)
  have hr := (SlotCenter.positive hs).2
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows K 1),
    (StairExchange.grows hs).eventually (eventually_ge_atTop b₀),
    BandSelector.eventual hs K] with m hc hm hsc hg ht hsel
  intro I P h he
  obtain ⟨_,hc',hf⟩ := hc
  have hx := (SlotCenter.positive hs).1.trans_le hc'
  obtain ⟨_,_,hk,h1,h2⟩ := hm
  obtain ⟨hq,_,hQ,_⟩ := hsc h1 h2
  have hp : ∀ i ∈ I, Primes (P i) := fun i hi q hq' => (Finset.mem_filter.mp (h.band i hi hq')).2
  have hi (f : Tags I P) (l : ℕ) :
      StairSelector.G0 s m (product f * l) = StairSelector.G0 s m l := by
    rw [← extend_prod]
    exact hsel I P h (extend f) (extend_mem f) l
  have hu : 4096*ratio s ≤ (bits s m:ℝ) := hb₀.le.trans (Nat.cast_le.mpr ht)
  have hb : (0:ℝ) < bits s m := lt_of_lt_of_le (by positivity) hu
  refine (TagStair.bound (N := N s m) (G := fun i => F s m i - center s m)
    rfl hk hq hQ (by positivity) hp (BandFamily.disjoint h hg) hi hf he).trans ?_
  apply (div_le_iff₀ hb).mpr
  linarith only [mul_le_mul_of_nonneg_right hu hx.le]

theorem reduce (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : Even K)
    (h : ∃ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      Square s p R n e d m I P) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P,
      Eligible s m J ε I P ∧ value s p R n e d m I P ≤ center s m / 512 := by
  apply BandReduce.reduce hs hK
  apply (h.and_eventually (eventual hs hd K p R n e)).mono
  intro m hm I P hf
  exact le_trans (le_abs_self _) (hm.2 I P hf (hm.1 I P hf))

end BPSW.TagExchange

#check @BPSW.TagExchange.eventual
#check @BPSW.TagExchange.reduce
#print axioms BPSW.TagExchange.eventual
#print axioms BPSW.TagExchange.reduce
