import BPSW.BandFamily
import BPSW.TagChoice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open Filter BPSW.BandGrid BPSW.BandFamily BPSW.TagChoice

namespace BPSW.MinorTrial

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

def low (i : ↥I) (f : Tags I P) := ∏ j : ↥I with j.val < i.val, (f j).val

def lowerSet (I : Finset ℕ) (P : ℕ → Finset ℕ) (i : ↥I) :=
  Finset.univ.image (low (P := P) i)

private def exponents (J b : ℕ) (i : ↥I) : ℕ :=
  ∑ j : ↥I with j.val < i.val, hi J b j.val

private theorem card_le {J b : ℕ} (h : Family J b I P) (i : ↥I) :
    (lowerSet I P i).card ≤ 2^exponents J b i := by
  have hs : lowerSet I P i ⊆ Finset.Icc 1 (2^exponents J b i) := by
    intro N hN
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hN
    have hm (j : ↥I) := Finset.mem_filter.mp (h.band j j.property (f j).property)
    refine Finset.mem_Icc.mpr ⟨Finset.prod_pos fun j _ => (hm j).2.pos, ?_⟩
    rw [exponents, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun j _ => (Finset.mem_Ioc.mp (hm j).1).2
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hs

private theorem exponent_budget {J b : ℕ} (h : Family J b I P)
    (hg : 10*(40*J)+4 ≤ g J b) (i : ↥I) :
    20 * (J*(Nat.log 2 b+1) + exponents J b i) ≤ lo J b i.val := by
  have hJ : 0 < J := h.card ▸ Finset.card_pos.mpr ⟨i.val, i.property⟩
  have hc : ((Finset.univ : Finset ↥I).filter (fun j => j.val < i.val)).card ≤ J :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [h.card])
  have hgrowth : 40*J ≤ 2^g J b := (show 40*J ≤ g J b by omega).trans Nat.lt_two_pow_self.le
  have hsum : (40*J)*exponents J b i ≤ J*lo J b i.val := calc
    _ = ∑ j : ↥I with j.val < i.val, (40*J)*hi J b j.val := by rw [exponents, Finset.mul_sum]
    _ ≤ ∑ _j : ↥I with _j.val < i.val, lo J b i.val := Finset.sum_le_sum fun j hj =>
      (Nat.mul_le_mul_right _ hgrowth).trans (BandGrid.gap (Finset.mem_filter.mp hj).2)
    _ = ((Finset.univ : Finset ↥I).filter (fun j => j.val < i.val)).card * lo J b i.val := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hlow : 40*exponents J b i ≤ lo J b i.val := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    simpa only [← mul_assoc, mul_comm J 40] using hsum
  have hbase := (BandSize.lower (K := J) (b := b) (C := 40*J) hg i.val).1
  rw [mul_assoc] at hbase
  omega

private theorem choices_le {J b : ℕ} (h : Family J b I P)
    (hg : 10*(40*J)+4 ≤ g J b) (i : ↥I) :
    (b^J*(lowerSet I P i).card)^20 ≤ 2^lo J b i.val := by
  have hr : b^J ≤ (2:ℕ)^(J*(Nat.log 2 b+1)) := by
    rw [mul_comm J, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le _
  calc
    _ ≤ ((2:ℕ)^(J*(Nat.log 2 b+1)) * 2^exponents J b i)^20 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hr (card_le h i)) _
    _ = (2:ℕ)^(20*(J*(Nat.log 2 b+1) + exponents J b i)) := by rw [← pow_add, ← pow_mul, mul_comm 20]
    _ ≤ (2:ℕ)^lo J b i.val := Nat.pow_le_pow_right (by decide) (exponent_budget h hg i)

theorem bound (J : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ i : ↥I, ∀ p ∈ P i, (b^J*(lowerSet I P i).card)^20 ≤ p := by
  filter_upwards [BandGrid.grows J (10*(40*J)+4)] with b hg
  intro I P h i p hp
  exact (choices_le h hg i).trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp
    (h.band i i.property hp)).1).1.le

theorem card_bound (J : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ i : ↥I, (lowerSet I P i).card^20 ≤ 2^lo J b i.val := by
  filter_upwards [BandGrid.grows J (10*(40*J)+4), eventually_gt_atTop (0 : ℕ)] with b hg hb
  intro I P h i
  have hc : (lowerSet I P i).card ≤ b^J*(lowerSet I P i).card :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)
  exact (Nat.pow_le_pow_left hc _).trans (choices_le h hg i)

end BPSW.MinorTrial

#check @BPSW.MinorTrial.low
#check @BPSW.MinorTrial.lowerSet
#check @BPSW.MinorTrial.bound
#check @BPSW.MinorTrial.card_bound
#print axioms BPSW.MinorTrial.bound
#print axioms BPSW.MinorTrial.card_bound
