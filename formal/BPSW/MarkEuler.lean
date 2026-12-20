import BPSW.MarkModel
import BPSW.SlotEuler

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators
open BPSW.PrimeMask BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkEuler

def band (x y : ℕ) : Finset ℕ :=
  (Finset.Ioc x y).filter Nat.Prime

theorem E_le {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    MarkModel.E S ≤ model S inv := by
  unfold MarkModel.E model inv
  apply Finset.prod_le_prod
  · intro p hp
    have h : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  · intro p hp
    have h : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _

theorem factor {x y : ℕ} (hxy : x ≤ y) :
    MassClass.V y = MassClass.V x * model (band x y) inv := by
  have hsub : mask 1 x ⊆ mask 1 y := by
    intro p hp
    obtain ⟨hpp, hpx, hp1⟩ := PrimeMask.mem.mp hp
    exact PrimeMask.mem.mpr ⟨hpp, hpx.trans hxy, hp1⟩
  have hband : (mask 1 y) \ (mask 1 x) = band x y := by
    ext p
    rw [Finset.mem_sdiff, band, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hy, hx⟩
      obtain ⟨hp, hpy, hp1⟩ := PrimeMask.mem.mp hy
      exact ⟨⟨lt_of_not_ge (fun h => hx (PrimeMask.mem.mpr ⟨hp, h, hp1⟩)), hpy⟩, hp⟩
    · rintro ⟨⟨hpx, hpy⟩, hp⟩
      exact ⟨PrimeMask.mem.mpr ⟨hp, hpy, hp.not_dvd_one⟩,
        fun hh => (not_le_of_gt hpx) (PrimeMask.mem.mp hh).2.1⟩
  have hsplit : mask 1 x ∪ band x y = mask 1 y := by
    rw [← hband, Finset.union_comm, Finset.sdiff_union_of_subset hsub]
  have hdis : Disjoint (mask 1 x) (band x y) := by
    rw [← hband]
    exact Finset.disjoint_sdiff
  unfold MassClass.V model
  rw [← Finset.prod_union hdis, hsplit]

theorem ratio {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    model (band x y) inv = MassClass.V y / MassClass.V x := by
  have hVx := (SlotEuler.upper (show 1 < x by omega)).1
  apply (eq_div_iff hVx.ne').mpr
  rw [mul_comm, ← factor hxy]

private theorem V_log {x : ℕ} (hx : 2 ≤ x) :
    MassClass.V x * Real.log (x : ℝ) ≤ 1 := by
  have hVx := (SlotEuler.upper (show 1 < x by omega)).1
  have hlog : Real.log (x : ℝ) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by linarith)
  have hmask : MassClass.V x * Real.log ((x : ℝ) + 1) ≤ 1 := by
    simpa only [Nat.totient_one, Nat.cast_one, mul_one, MassClass.V] using
      (PrimeMask.bound (m := 1) (show 1 ≤ x by omega) (by decide : 0 < (1:ℕ)))
  exact (mul_le_mul_of_nonneg_left hlog hVx.le).trans hmask

theorem ratio_bounds {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.log (x : ℝ) / (4 * (1 + 48 * Real.log (y : ℝ))) ≤ MassClass.V y / MassClass.V x ∧
      MassClass.V y / MassClass.V x ≤ 4 * (1 + 48 * Real.log (x : ℝ)) / Real.log (y : ℝ) := by
  have hy : 2 ≤ y := hx.trans hxy
  obtain ⟨hVx, hCx⟩ := SlotEuler.upper (show 1 < x by omega)
  obtain ⟨hVy, hCy⟩ := SlotEuler.upper (show 1 < y by omega)
  have hlx : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hly : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hCy_pos : 0 < 4 * (1 + 48 * Real.log (y : ℝ)) := by positivity
  have hleft : 1 / (4 * (1 + 48 * Real.log (y : ℝ))) ≤ MassClass.V y := by
    apply (div_le_iff₀ hCy_pos).mpr
    simpa only [mul_comm] using (div_le_iff₀ hVy).mp hCy
  have hright : Real.log (x : ℝ) ≤ 1 / MassClass.V x := by
    apply (le_div_iff₀ hVx).mpr
    simpa only [mul_comm] using V_log hx
  have hVy' : MassClass.V y ≤ 1 / Real.log (y : ℝ) := (le_div_iff₀ hly).mpr (V_log hy)
  constructor
  · calc
      _ = (1 / (4 * (1 + 48 * Real.log (y : ℝ)))) * Real.log (x : ℝ) := by ring
      _ ≤ MassClass.V y * (1 / MassClass.V x) := mul_le_mul hleft hright hlx.le hVy.le
      _ = _ := by ring
  · calc
      _ = MassClass.V y * (1 / MassClass.V x) := by ring
      _ ≤ (1 / Real.log (y : ℝ)) * (4 * (1 + 48 * Real.log (x : ℝ))) :=
        mul_le_mul hVy' hCx (by positivity) (by positivity)
      _ = _ := by ring

theorem bound {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    MarkModel.E (band x y) ≤ MassClass.V y / MassClass.V x ∧
      MarkModel.E (band x y) ≤ 4 * (1 + 48 * Real.log (x : ℝ)) / Real.log (y : ℝ) := by
  have he := E_le (S := band x y) (fun p hp => (Finset.mem_filter.mp hp).2.two_le)
  rw [ratio hx hxy] at he
  exact ⟨he, he.trans (ratio_bounds hx hxy).2⟩

end BPSW.MarkEuler

#check @BPSW.MarkEuler.E_le
#check @BPSW.MarkEuler.factor
#check @BPSW.MarkEuler.ratio
#check @BPSW.MarkEuler.ratio_bounds
#check @BPSW.MarkEuler.bound
#print axioms BPSW.MarkEuler.E_le
#print axioms BPSW.MarkEuler.factor
#print axioms BPSW.MarkEuler.ratio
#print axioms BPSW.MarkEuler.ratio_bounds
#print axioms BPSW.MarkEuler.bound
