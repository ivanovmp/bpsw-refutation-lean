import BPSW.ScoreCrt
import BPSW.SievePrimitive

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveFourier BPSW.SievePrimitive

namespace BPSW.ScoreFourier

/-- Separate the conductor from the coprimality condition in a packet sum. -/
theorem reduce (F : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (i : Packet) (hf : i.1 ∣ d) :
    SievePrimitive.sum (F.filter fun u => u.Coprime d) w i =
      SievePrimitive.sum (F.filter fun u => u.Coprime (d/i.1)) w i := by
  simp only [SievePrimitive.sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  have hc : u.Coprime d ↔ u.Coprime (d/i.1) ∧ u.Coprime i.1 := by
    rw [← Nat.coprime_mul_iff_right, Nat.div_mul_cancel hf]
  by_cases hu : u.Coprime i.1
  · by_cases hv : u.Coprime (d / i.1)
    · rw [if_pos (hc.mpr ⟨hv, hu⟩), if_pos hv]
    · rw [if_neg (fun h => hv (hc.mp h).1), if_neg hv]
  · have hz := i.2.map_nonunit (fun h => hu ((ZMod.isUnit_iff_coprime u i.1).mp h))
    simp [hc, hu, hz]

/-- A packet family covering the nontrivial conductors controls every unit class. -/
theorem dist (F : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (P : Finset Packet)
    (hp : ∀ i : Packet, 1 < i.1 → i.1 ∣ d → i.2.IsPrimitive → i ∈ P) :
    ScoreCrt.Dist F w d
      ((∑ i ∈ P, ‖SievePrimitive.sum (F.filter fun u => u.Coprime d) w i‖) / (d.totient : ℝ)) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let F' := F.filter fun u => u.Coprime d
  let π := MonoidHom.id (ZMod d)ˣ
  have hπ : Function.Surjective π := fun x => ⟨x, rfl⟩
  let value := fun i : Packet => ‖SievePrimitive.sum F' w i‖
  let C := (Finset.univ : Finset (Dual (ZMod d)ˣ)).erase 1
  have hsub : C.image (key π) ⊆ P := by
    intro i hi
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁, h₂, h₃⟩ := valid π hπ χ (Finset.mem_erase.mp hχ).1
    exact hp _ h₁ h₂ h₃
  have hs : (∑ χ ∈ C, value (key π χ)) ≤ ∑ i ∈ P, value i := by
    rw [← Finset.sum_image (injective π hπ).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  intro b hb
  let y : (ZMod d)ˣ := -ZMod.unitOfCoprime b hb
  have hy : (y : ZMod d) = -(b : ZMod d) := by simp [y, ZMod.coe_unitOfCoprime]
  let uval (u : ℕ) : (ZMod d)ˣ := if hu : u.Coprime d then ZMod.unitOfCoprime u hu else 1
  have huval (u : ℕ) (hu : u.Coprime d) : (uval u : ZMod d) = u := by
    rw [show uval u = ZMod.unitOfCoprime u hu from dif_pos hu, ZMod.coe_unitOfCoprime]
  have hres (u : ℕ) : d ∣ u+b ↔ (u : ZMod d) = y := by
    rw [hy, ← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  have hmem (u : ℕ) (hu : u.Coprime d) : uval u ∈ ({y} : Finset (ZMod d)ˣ) ↔ d ∣ u+b := by
    rw [Finset.mem_singleton, hres, ← huval u hu, Units.val_inj]
  have hcount :
      count F' w uval {y} = ∑ u ∈ F with d ∣ u+b, w u := by
    simp only [count, F', Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : d ∣ u+b
    · have hcu := (ZMod.isUnit_iff_coprime u d).mp ((hres u).mp h ▸ y.isUnit)
      simp [hcu, (hmem u hcu).mpr h, h]
    · by_cases hcu : u.Coprime d
      · simp [(hmem u hcu).not.mpr h, h]
      · simp [hcu, h]
  have hraw (χ : Dual (ZMod d)ˣ) :
      raw F' w uval χ = SievePrimitive.sum F' w (key π χ) := by
    apply eq_sum π
    intro u hu _
    exact ⟨uval u, huval u (Finset.mem_filter.mp hu).2, rfl⟩
  have hdisc := discrepancy F' w uval {y} (fun χ => value (key π χ))
    (fun _ _ => norm_nonneg _) (fun χ _ _ => by rw [hraw])
  simp only [Finset.card_singleton, Nat.cast_one, one_mul, ZMod.card_units_eq_totient, hcount] at hdisc
  have htot : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  apply (le_div_iff₀ htot).mpr
  rw [← abs_of_nonneg htot.le, ← abs_mul, sub_mul, ScoreCrt.avg,
    div_mul_cancel₀ _ htot.ne', mul_comm (∑ u ∈ F with d ∣ u+b, w u)]
  exact hdisc.trans hs

end BPSW.ScoreFourier

#check @BPSW.ScoreFourier.reduce
#check @BPSW.ScoreFourier.dist
#print axioms BPSW.ScoreFourier.reduce
#print axioms BPSW.ScoreFourier.dist
