import BPSW.MarkStair
import BPSW.MarkFee
import BPSW.MarkPower
import BPSW.StairExchange

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkExchange


open BPSW.StairTriangle BPSW.BoxDyadic BPSW.SlotCut BPSW.MarkLoss BPSW.ShiftTriangle
open BPSW.MassBox BPSW.MassData BPSW.SlotCenter BPSW.FreezeBound BPSW.FreezeFixed

def Eligible (s m K : ℕ) (ε : ℝ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  I.card ≤ K ∧ (∑ i ∈ I, MarkModel.E (P i)) ≤ ε ∧
  ∀ i ∈ I, ∀ q ∈ P i, q.Prime ∧ (bits s m)^2 < q ∧ q ≤ W s m

noncomputable def value (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) :=
  stair (N s m) (bits s m) (bits s m/d) (2^StairExchange.q (bits s m))
    (term (fun i => (F s m i - center s m) * Z I P (i-1))
      (delta (W s m) (SlotPrice.C (W s m))) (beta (N s m) p R (W s m) n e))

variable {s d R : ℕ}

theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (p n : ℕ) (e : ℝ) (hR : 0 < R) (K : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ I P, Eligible s m K ε I P →
      |StairExchange.value s p R n e d m - value s p R n e d m I P| ≤ center s m / 512 := by
  have hr := (SlotCenter.positive hs).2
  have hc : 0 ≤ budget n R e := mul_nonneg
    (zero_le_one.trans (FreezeHarmonic.C_ge_one n)) (FreezeSum.positive n R e)
  let A := 2 * ratio s * budget n R e
  have ha : 0 ≤ A := by unfold A; positivity
  let η := 1/512/(A+1)
  have he : 0 < η := by unfold η; positivity
  let ε := η/2 / (2*(7040*(d:ℝ)+1))
  have he' : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he',?_⟩
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((197*(K:ℝ)+394)/(η/2))
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+2)),
    MarkScale.eventual hs hd,MarkPower.eventual hs hd,FreezeExchange.height hs n]
    with m h hs' hsc ht hm hpow hh
  intro I P hI
  obtain ⟨hN,hc',hf⟩ := h
  have hx := (SlotCenter.positive hs).1.trans_le hc'
  obtain ⟨_,_,hk,h1,h2⟩ := hs'
  have hq := (hsc h1 h2).1
  obtain ⟨hw,hz,hL,hl,_,hV,hC⟩ := hm
  let b := bits s m
  have hb : 2 ≤ b := by omega
  let S := (PrimeMask.mask 1 (W s m)).filter (fun q => b^2 < q)
  have hS (q : ℕ) (hq : q ∈ S) : b^2 < q := (Finset.mem_filter.mp hq).2
  have hp (q : ℕ) (hq : q ∈ S) : 5 ≤ q :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hb 2) (hS q hq)
  have hi (i : ℕ) (hi : i ∈ I) : P i ⊆ S := by
    intro q hq'
    obtain ⟨hp',hl',hu⟩ := hI.2.2 i hi q hq'
    exact Finset.mem_filter.mpr ⟨PrimeMask.mem.mpr ⟨hp',hu,fun hd' => hp'.ne_one (Nat.dvd_one.mp hd')⟩,hl'⟩
  have h0 : 0 ≤ H (N s m) := (show 0 ≤ 6*(n:ℝ) by positivity).trans hh
  have hprice := MarkFee.bound he'.le hw hz (by omega : 1 ≤ b) h0 hpow hV hC hS hI.1 hI.2.1
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hu : (197*(K:ℝ)+394)/b ≤ η/2 := by
    rw [div_le_iff₀ hb',mul_comm (η/2)]
    exact (div_le_iff₀ (by positivity)).mp (hb₀.le.trans (Nat.cast_le.mpr (by omega : b₀ ≤ b)))
  have ht' : 2*(7040*(d:ℝ)+1)*ε + (197*K+394)/(b:ℝ) ≤ η := by
    rw [show 2*(7040*(d:ℝ)+1)*ε = η/2 from mul_div_cancel₀ _ (by positivity)]
    linarith only [hu]
  refine (MarkStair.bound (p := p) (e := e) (N := N s m) rfl hk hq hN hR hw hz hl hL
    (Finset.filter_subset _ _) hp hi (hprice.trans ht') he.le (by positivity) hf hh).trans ?_
  have hu' : A*η ≤ 1/512 := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le) ?_
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hu' hx.le).trans_eq ?_)
  · unfold A; ring
  · ring

end BPSW.MarkExchange

#check @BPSW.MarkExchange.eventual
#print axioms BPSW.MarkExchange.eventual
