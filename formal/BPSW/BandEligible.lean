import BPSW.BandFamily
import BPSW.MarkExchange

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter 

namespace BPSW.BandEligible


open BPSW.BandGrid BPSW.BandFamily BPSW.BandSize BPSW.BoxDyadic BPSW.SlotCut

variable {K s b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ} {ε : ℝ}

theorem small (K : ℕ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ I P, Family K b I P → ∑ i ∈ I, MarkModel.E (P i) ≤ ε := by
  let δ := ε / ((K:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨t,ht⟩ := exists_nat_gt (200/δ^2)
  filter_upwards [grows K t] with b hb
  intro I P h
  have ht' : 200/δ^2 ≤ (2:ℝ)^(g K b) := ht.le.trans (by
    exact_mod_cast hb.trans Nat.lt_two_pow_self.le)
  have hu : 200/(2:ℝ)^(g K b) ≤ δ^2 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ht'
  have hv (i : ℕ) (hi : i ∈ I) : MarkModel.E (P i) ≤ δ :=
    le_of_sq_le_sq ((h.price i hi).trans hu) hd.le
  refine (Finset.sum_le_sum hv).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,h.card]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem eligible (hs : 100 ≤ s) (K : ℕ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      MarkExchange.Eligible s m K ε I P := by
  filter_upwards [(StairExchange.grows hs).eventually (small K he),
    (StairExchange.grows hs).eventually (grows K 32),
    (StairExchange.grows hs).eventually (eventually_ge_atTop 1)] with m h hg hb
  intro I P hf
  refine ⟨hf.card.le,h I P hf,?_⟩
  intro i hi' p hp
  obtain ⟨hx,hp'⟩ := Finset.mem_filter.mp (hf.band i hi' hp)
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hx
  have ht := (BandSize.lower (K := K) (b := bits s m) (C := 2) (by omega) i).2
  have hiK := Nat.le_of_lt_succ (Finset.mem_range.mp (hf.small hi'))
  have h8 := (limits hb (by omega : 1 ≤ g K (bits s m)) hiK).2.1
  have h4 : hi K (bits s m) i ≤ index s m := (SlotCut.root _ _ _).mpr
    ((Nat.pow_le_pow_right (by unfold hi; positivity) (by decide : 4 ≤ 8)).trans h8)
  exact ⟨hp',ht.trans_lt hl,hu.trans (Nat.pow_le_pow_right (by decide) h4)⟩

end BPSW.BandEligible

#check @BPSW.BandEligible.small
#check @BPSW.BandEligible.eligible
#print axioms BPSW.BandEligible.small
#print axioms BPSW.BandEligible.eligible
