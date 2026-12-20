import BPSW.CutoffMenu
import BPSW.PrimeBand
import Mathlib.Data.Fintype.BigOperators

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.SieveCrt BPSW.CutoffFiber

namespace BPSW.CutoffKernel

variable {J Z j : ℕ} (s : Menu J) {H : Finset ℕ}

noncomputable def K : Option (↥H) → U s.L → ℝ
  | none, _ => 1/(s.L.totient:ℝ)
  | some r, u => if (r.val : ZMod s.L) = u then 1/(r.val:ℝ) else 0

theorem pos (a : Option (↥H)) (u : U s.L) : 0 ≤ K s a u := by
  cases a <;> rw [K]
  · positivity
  split <;> positivity

theorem row (h : ∀ r ∈ H, r.Prime ∧ s.L < r) (a : Option (↥H)) :
    (∑ u, K s a u) = 1/(a.elim 1 (fun r => r.val):ℕ) := by
  cases a with
  | none =>
    have ht := Nat.totient_pos.mpr (NeZero.pos s.L)
    simp only [K,Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,
      nsmul_eq_mul,Option.elim_none,Nat.cast_one]
    field_simp
  | some r =>
    obtain ⟨hp,hl⟩ := h r.val r.property
    have hc := hp.coprime_iff_not_dvd.mpr fun hd =>
      (not_le.mpr hl) (Nat.le_of_dvd (NeZero.pos s.L) hd)
    let w := ZMod.unitOfCoprime r.val hc
    have he (u : U s.L) : (r.val : ZMod s.L) = u ↔ w = u := by
      unfold w
      rw [← Units.val_inj,ZMod.coe_unitOfCoprime]
    simp [K,he]

theorem column (hz : 1 < Z) (hl : s.L^2 ≤ Z) (j : ℕ)
    (h : ∀ r ∈ H, r.Prime ∧ Z < r ∧ r ≤ Z*2^j) (u : U s.L) :
    (∑ a : Option (↥H), K s a u) ≤
      (1 + j * (3528 / Real.log Z)) / (s.L.totient:ℝ) := by
  rw [Fintype.sum_option]
  simp only [K]
  rw [Finset.sum_coe_sort H (fun r => if (r : ZMod s.L) = u then 1/(r:ℝ) else 0),
    ← Finset.sum_filter]
  have hh (r : ℕ) (hr : r ∈ H.filter fun r : ℕ => (r : ZMod s.L) = u) :
      r.Prime ∧ Z < r ∧ r ≤ Z*2^j ∧ Nat.ModEq s.L r (u : ZMod s.L).val := by
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
    obtain ⟨hp,hd,hu⟩ := h r hr
    exact ⟨hp,hd,hu,(ZMod.natCast_eq_natCast_iff _ _ _).mp
      (he.trans (ZMod.natCast_zmod_val _).symm)⟩
  refine le_trans (add_le_add le_rfl (PrimeBand.upper _ hz (NeZero.pos s.L) hl j hh)) ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  exact le_of_eq (by ring)

theorem compare (h : ∀ r ∈ H, r.Prime ∧ s.L < r) (a : Option (↥H)) (u : U s.L)
    (hu : K s a u ≠ 0) (i : Fin J) :
    a.elim 1 (fun r => Nat.gcd (r.val-1) (s.E i)) ≤ Nat.gcd (res u) (s.E i) := by
  have hp := Nat.pos_of_dvd_of_pos (s.dvd i) (NeZero.pos s.L)
  cases a with
  | none => exact Nat.gcd_pos_of_pos_right _ hp
  | some r =>
    rw [K] at hu
    split at hu
    · rename_i he
      have hh := (h r.val r.property).1
      have hm (m) (hd : m ∣ s.E i) (hm : m ∣ r.val-1) : m ∣ res u := by
        rw [iff_one s.hl (hd.trans (s.dvd i)),← Units.val_inj,
          reduce _ _ he.symm,Units.val_one]
        exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
          ((Nat.modEq_iff_dvd' hh.one_lt.le).mpr hm).symm).trans Nat.cast_one
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp)
        (Nat.dvd_gcd (hm _ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
          (Nat.gcd_dvd_right _ _))
    exact (hu rfl).elim

end BPSW.CutoffKernel

#check @BPSW.CutoffKernel.pos
#check @BPSW.CutoffKernel.row
#check @BPSW.CutoffKernel.column
#check @BPSW.CutoffKernel.compare
#print axioms BPSW.CutoffKernel.pos
#print axioms BPSW.CutoffKernel.row
#print axioms BPSW.CutoffKernel.column
#print axioms BPSW.CutoffKernel.compare
