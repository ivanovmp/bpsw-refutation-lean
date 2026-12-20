import BPSW.SieveMangoldt
import BPSW.SievePowers

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction BPSW.SieveBilinear BPSW.SievePrimitive BPSW.SieveConvolution
open BPSW.SieveBands (packets value)

namespace BPSW.SieveMean

variable {k U Y₀ Y F D : ℕ} {except : Packet → Prop} {g : ℕ → ℝ}

noncomputable def tags (Y₀ Y : ℕ) := (Finset.Ioc Y₀ Y).filter Nat.Prime

noncomputable def w (g : ℕ → ℝ) (n : ℕ) := g n * Real.log n / n

noncomputable def weighted (Y₀ Y : ℕ) (g : ℕ → ℝ) (i : Packet) :=
  ∑ n ∈ Finset.Ioc Y₀ Y, (g n : ℂ) * weight (coeff Λ) i n

noncomputable def error (k Y₀ Y : ℕ) : ℝ :=
  (Nat.sqrt Y : ℝ) * k * ((Y₀:ℝ)⁻¹ * (1 + Real.log Y))

/-- The same difference estimate holds for every character, including at the principal term. -/
theorem remove (i : Packet) (h0 : 0 < Y₀) (hY : Y₀ ≤ Y) (hk : Y ≤ 2^k)
    (hg : ∀ n ∈ Finset.Ioc Y₀ Y, 0 ≤ g n ∧ g n ≤ 1) :
    ‖weighted Y₀ Y g i - SievePrimitive.sum (tags Y₀ Y) (w g) i‖ ≤ error k Y₀ Y := by
  let T := Finset.Ioc Y₀ Y
  let C := T.filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  let f (n : ℕ) := (g n : ℂ) * weight (coeff Λ) i n
  have he : weighted Y₀ Y g i - SievePrimitive.sum (tags Y₀ Y) (w g) i =
      ∑ n ∈ C, f n := by
    unfold weighted SievePrimitive.sum tags C T
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : Nat.Prime n
    · simp [hn, weight, coeff, w, vonMangoldt_apply_prime hn]
      ring
    · by_cases h : IsPrimePow n
      · simp [hn,h,f]
      · simp [hn,h,weight,coeff,vonMangoldt_eq_zero_iff.mpr h]
  rw [he]
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast h0.trans_le hY)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ C, (Y₀:ℝ)⁻¹ * (1+Real.log Y) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have ht := (Finset.mem_filter.mp hn).1
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp ht
      obtain ⟨hg0,hg1⟩ := hg n ht
      unfold f weight coeff
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hg0]
      refine (mul_le_of_le_one_left (norm_nonneg _) hg1).trans ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (i.2.norm_le_one _)).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
        Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
      refine mul_le_mul ?_ (vonMangoldt_le_log.trans (SieveTypeTwo.upper (h0.trans hl) hu))
        vonMangoldt_nonneg (by positivity)
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hl.le)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      unfold error
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast SievePowers.count (a := Y₀) le_rfl hk

noncomputable def cost (k U Y₀ Y F : ℕ) :=
  SieveMangoldt.cost k U Y₀ Y F + (F:ℝ)^2 * error k Y₀ Y

theorem bound (D F : ℕ) (except : Packet → Prop) (hU : 0 < U)
    (hu : U^2 ≤ Y₀) (hY : Y₀ ≤ Y) (hk : Y ≤ 2^k)
    (hg : ∀ n ∈ Finset.Ioc Y₀ Y, 0 ≤ g n ∧ g n ≤ 1) (hp : SieveInterval.Peak Y₀ Y g) :
    (∑ i ∈ packets D F except, value (tags Y₀ Y) (w g) i) ≤ cost k U Y₀ Y F := by
  have h0 := (show 0 < U^2 by positivity).trans_le hu
  have hl := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast h0.trans_le hY)
  have he (i : Packet) : value (tags Y₀ Y) (w g) i ≤
      ‖weighted Y₀ Y g i‖ + error k Y₀ Y := by
    have hh := remove i h0 hY hk hg
    unfold value
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl hh)
  refine (Finset.sum_le_sum (s := packets D F except) (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  unfold cost
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast SieveSmall.count F D except) (by unfold error; positivity))
  have hc : 0 ≤ SieveMangoldt.cost k U Y₀ Y F := by
    unfold SieveMangoldt.cost SieveMangoldt.fee SieveTypeTwo.cost H
    positivity
  simpa only [one_mul,weighted] using
    SieveInterval.mean (packets D F except) (weight (coeff Λ)) g hc zero_le_one hg hp
      (fun a b ha hab hb => SieveMangoldt.bound D F except hU hu ha hab.le hb hk)

end BPSW.SieveMean

#check @BPSW.SieveMean.remove
#check @BPSW.SieveMean.bound
#print axioms BPSW.SieveMean.remove
#print axioms BPSW.SieveMean.bound
