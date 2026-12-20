import BPSW.SieveCut
import BPSW.SieveInterval
import BPSW.SievePairs

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical ComplexConjugate
open BPSW.SievePrimitive BPSW.SieveBands BPSW.SieveCut

namespace BPSW.SieveBilinear

variable {U Y F D k : ℕ} {except : Packet → Prop}

noncomputable def H (U Y F : ℕ) : ℝ :=
  1 + Real.log Y + (F:ℝ)^2 * ((U:ℝ)⁻¹ * (2*(F:ℝ)^2))

noncomputable def weight (x : ℕ → ℂ) (i : Packet) (n : ℕ) : ℂ :=
  (↑((n:ℝ)⁻¹) : ℂ) * x n * i.2 (n : ZMod i.1)

noncomputable def energy (U Y : ℕ) (x : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Finset.Ioc U Y, (n:ℝ)⁻¹ * ‖x n‖^2

theorem harmonic (U Y : ℕ) :
    (∑ i ∈ Finset.Ioc U Y, (i:ℝ)⁻¹) ≤ 1 + Real.log Y := by
  have hh := harmonic_le_one_add_log Y
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hh
  intro i hi
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
  exact Finset.mem_Icc.mpr ⟨by omega,hu⟩

theorem pos (U F : ℕ) (hY : 0 < Y) : 0 < H U Y F := by
  have ht := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast hY)
  unfold H
  positivity

theorem charge (hU : 0 < U) (hY : 0 < Y) (D F : ℕ) (except : Packet → Prop)
    (x : ℕ → ℂ) :
    Charge (packets D F except) (Finset.Ioc U Y) (weight x)
      (fun i => H U Y F * ((i:ℝ)⁻¹ * ‖x i‖^2)) := by
  have hp := pos U F hY
  let f (i : Packet) (n : ℕ) := i.2 (n : ZMod i.1)
  have hc : ((packets D F except).card:ℝ) ≤ (F:ℝ)^2 := by
    exact_mod_cast SieveSmall.count F D except
  constructor
  · intro i _
    positivity
  intro A hA
  rw [← Finset.mul_sum]
  refine SieveGram.dual (w := fun n : ℕ => (n:ℝ)⁻¹)
    (D := (U:ℝ)⁻¹ * (2*(F:ℝ)^2)) (f := f)
    (fun i _ => by positivity) (by positivity) ?_ ?_ hp ?_ hA x
  · exact fun a _ i _ => a.2.norm_le_one _
  · intro a ha b hb hn
    refine SieveInterval.reciprocal
      (fun n => f a n * conj (f b n)) (SievePairs.pair ha hb hn)
      (by positivity) (by positivity) ?_
    intro i hi
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast hU)
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hi).1.le)
  · exact add_le_add (harmonic U Y) (mul_le_mul_of_nonneg_right hc (by positivity))

noncomputable def window (x y : ℕ → ℂ) (U Y a b : ℕ) (i : Packet) : ℂ :=
  ∑ m ∈ Finset.Ioc U Y, ∑ n ∈ Finset.Ioc U Y,
    if m*n ∈ Finset.Ioc a b then weight x i m * weight y i n else 0

/-- All primitive packets in a product window, including repeated conductors. -/
theorem bound (hU : 0 < U) (hY : 0 < Y) (hk : Y ≤ 2^k)
    (D F : ℕ) (except : Packet → Prop) (x y : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ packets D F except, ‖window x y U Y a b i‖) ≤
      ((k:ℝ)+1) * (H U Y F * (energy U Y x + energy U Y y)) := by
  let I := Finset.Ioc U Y
  let S := packets D F except
  let z (t : ℕ) (i : Packet) := cut (weight x i) (weight y i) I I t
  let C := ((k:ℝ)+1) * (H U Y F * (energy U Y x + energy U Y y))
  have hz (t : ℕ) : 2 * ∑ i ∈ S, ‖z t i‖ ≤ C := by
    have hh := hyperbola (charge hU hY D F except x) (charge hU hY D F except y)
      t k 0 (Finset.Subset.refl I) (Finset.Subset.refl I) (by
        intro m hm
        obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hm
        omega)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at hh
    exact hh
  have hw (i : Packet) : window x y U Y a b i = z b i - z a i := by
    unfold window z cut I
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Finset.mem_Ioc]
    by_cases h : m*n ≤ a
    · simp [h, h.trans hab, not_lt.mpr h]
    · simp [h, not_le.mp h]
  refine (Finset.sum_le_sum (s := S) (fun i _ =>
    show ‖window x y U Y a b i‖ ≤ ‖z b i‖ + ‖z a i‖ by
      rw [hw]; exact norm_sub_le _ _)).trans ?_
  rw [Finset.sum_add_distrib]
  change _ ≤ C
  linarith only [hz a,hz b]

end BPSW.SieveBilinear

#check @BPSW.SieveBilinear.harmonic
#check @BPSW.SieveBilinear.pos
#check @BPSW.SieveBilinear.charge
#check @BPSW.SieveBilinear.bound
#print axioms BPSW.SieveBilinear.harmonic
#print axioms BPSW.SieveBilinear.pos
#print axioms BPSW.SieveBilinear.charge
#print axioms BPSW.SieveBilinear.bound
