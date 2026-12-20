import BPSW.TagSize

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators
open BPSW.BoxDyadic BPSW.BandGrid BPSW.BandFamily BPSW.TagChoice

namespace BPSW.TagRange

theorem bounds {s m K : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hb : 0 < bits s m) (hg : max (K+3) 32 ≤ g K (bits s m))
    (h : Family K (bits s m) I P) (hK : 1 ≤ K) (f : Tags I P) :
    let b := bits s m
    let y := Nat.log 2 (product f)
    (∑ i ∈ I, lo K b i) ≤ y ∧ y ≤ (∑ i ∈ I, hi K b i) ∧
      b ≤ y^10 ∧ y+3 ≤ SlotCut.index s m := by
  let b := bits s m
  let y := Nat.log 2 (product f)
  change (∑ i ∈ I, lo K b i) ≤ y ∧ y ≤ (∑ i ∈ I, hi K b i) ∧
    b ≤ y^10 ∧ y+3 ≤ SlotCut.index s m
  have hg1 : K+3 ≤ g K b := (le_max_left _ _).trans hg
  have hg2 : 1 ≤ g K b := (by decide : 1 ≤ 32).trans ((le_max_right _ _).trans hg)
  have htag (i : ℕ) (hI : i ∈ I) :
      (2:ℕ)^(lo K b i) < extend f i ∧ extend f i ≤ (2:ℕ)^(hi K b i) :=
    Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.band i hI (extend_mem f i hI))).1
  have hpos : 0 < product f := TagChoice.positive
    (fun i hI p hp => (Finset.mem_filter.mp (h.band i hI hp)).2) f
  have hpow : (2:ℕ)^y ≤ product f := Nat.pow_log_le_self 2 hpos.ne'
  have hlo : (2:ℕ)^(∑ i ∈ I, lo K b i) ≤ product f := calc
    _ = ∏ i ∈ I, (2:ℕ)^(lo K b i) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ i ∈ I, extend f i := Finset.prod_le_prod' (fun i hi => (htag i hi).1.le)
    _ = _ := extend_prod f
  have hhi : product f ≤ (2:ℕ)^(∑ i ∈ I, hi K b i) := calc
    _ = ∏ i ∈ I, extend f i := (extend_prod f).symm
    _ ≤ ∏ i ∈ I, (2:ℕ)^(hi K b i) := Finset.prod_le_prod' (fun i hi => (htag i hi).2)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
  have hyl : (∑ i ∈ I, lo K b i) ≤ y := Nat.le_log_of_pow_le (by decide : 1 < 2) hlo
  have hyh : y ≤ (∑ i ∈ I, hi K b i) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans hhi)
  have hn : I.Nonempty := Finset.card_pos.mp (by rw [h.card]; exact hK)
  obtain ⟨i, hi⟩ := hn
  have hiK := Nat.le_of_lt_succ (Finset.mem_range.mp (h.small hi))
  have hyi : lo K b i ≤ y :=
    (Finset.single_le_sum (fun (j : ℕ) (_ : j ∈ I) => Nat.zero_le (lo K b j)) hi).trans hyl
  have hyb : b ≤ y^10 :=
    (BandGrid.limits hb hg2 hiK).1.le.trans (Nat.pow_le_pow_left hyi 10)
  refine ⟨hyl, hyh, hyb, ?_⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2:ℕ)^(y+3) = 8*2^y := by rw [pow_add, show (2:ℕ)^3 = 8 by decide, mul_comm]
    _ ≤ 8*product f := Nat.mul_le_mul_left _ hpow
    _ ≤ _ := TagSize.bound hb hg1 h f

end BPSW.TagRange

#check @BPSW.TagRange.bounds
#print axioms BPSW.TagRange.bounds
