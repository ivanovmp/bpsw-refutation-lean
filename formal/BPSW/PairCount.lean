import BPSW.MarkTail
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators

namespace BPSW.PairCount

private theorem multiples {A : Finset ℕ} {M p : ℕ} (hp : 0 < p)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    (A.filter (fun a => p ∣ a)).card ≤ M/p := by
  have hc : (A.filter (fun a => p ∣ a)).card ≤ (Finset.Icc 1 (M/p)).card := by
    apply Finset.card_le_card_of_injOn (fun a => a/p)
    · intro a ha
      obtain ⟨ha', hd⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha0, haM⟩ := hA a ha'
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd ha0 hd) hp, Nat.div_le_div_right haM⟩
    · intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have he' := congrArg (fun x : ℕ => x*p) he
      simpa only [Nat.div_mul_cancel ha', Nat.div_mul_cancel hb'] using he'
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc

theorem bound {A : Finset ℕ} {Y L : ℕ} (hL : 1 ≤ L)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → L < p) :
    (((A ×ˢ A).filter (fun x => ¬ x.1.Coprime x.2)).card : ℝ) ≤ 4*(Y:ℝ)^2/L := by
  let S := (Finset.Ioc L (2*Y)).filter Nat.Prime
  let F (p : ℕ) := A.filter (fun a => p ∣ a)
  let Bad := (A ×ˢ A).filter (fun x => ¬ x.1.Coprime x.2)
  change (Bad.card : ℝ) ≤ 4*(Y:ℝ)^2/L
  have hl (p : ℕ) (hp : p ∈ S) : L < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hp (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  have hCover : Bad ⊆ S.biUnion (fun p => F p ×ˢ F p) := by
    intro x hx
    obtain ⟨hxx, hnc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxa, hxb⟩ := Finset.mem_product.mp hxx
    obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd
      (show Nat.gcd x.1 x.2 ≠ 1 from hnc)
    have hpa := hd.trans (Nat.gcd_dvd_left _ _)
    have hpb := hd.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨ha0, haY, haL⟩ := hA x.1 hxa
    have hps : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨haL p hprime hpa, (Nat.le_of_dvd ha0 hpa).trans haY⟩, hprime⟩
    exact Finset.mem_biUnion.mpr ⟨p, hps, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hxa, hpa⟩, Finset.mem_filter.mpr ⟨hxb, hpb⟩⟩⟩
  have hCard : Bad.card ≤ ∑ p ∈ S, (F p).card^2 := calc
    Bad.card ≤ (S.biUnion (fun p => F p ×ˢ F p)).card := Finset.card_le_card hCover
    _ ≤ ∑ p ∈ S, (F p ×ˢ F p).card := Finset.card_biUnion_le
    _ = _ := by simp only [Finset.card_product, pow_two]
  have hEach (p : ℕ) (hps : p ∈ S) : ((F p).card : ℝ) ≤ 2*(Y:ℝ)/(p:ℝ) := by
    have hp0 := (hp p hps).pos
    have hm : (F p).card ≤ 2*Y/p := multiples hp0 (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩)
    apply (le_div_iff₀ (Nat.cast_pos.mpr hp0)).mpr
    exact_mod_cast ((Nat.le_div_iff_mul_le hp0).mp hm)
  calc
    _ ≤ ∑ p ∈ S, ((F p).card : ℝ)^2 := by exact_mod_cast hCard
    _ ≤ ∑ p ∈ S, (2*(Y:ℝ)/(p:ℝ))^2 :=
      Finset.sum_le_sum (fun p hps => pow_le_pow_left₀ (Nat.cast_nonneg _) (hEach p hps) 2)
    _ = (4*(Y:ℝ)^2) * ∑ p ∈ S, (1:ℝ)/(p:ℝ)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_pow]
      ring
    _ ≤ (4*(Y:ℝ)^2) * (1/(L:ℝ)) :=
      mul_le_mul_of_nonneg_left (MarkTail.bound hL hl) (by positivity)
    _ = _ := by ring

end BPSW.PairCount

#check @BPSW.PairCount.bound
#print axioms BPSW.PairCount.bound
