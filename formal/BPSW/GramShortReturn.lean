import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped Classical

namespace BPSW.GramShortReturn

/-- The first `F + 1` residues occupy `F` equal-width boxes. -/
theorem boxes (ξ : ℤ) {G F : ℕ} (hG : 0 < G) (hF : 0 < F) :
    ∃ d : ℕ, 0 < d ∧ d ≤ F ∧ ∃ a : ℤ, (F:ℤ) * |(d:ℤ)*ξ-a*G| ≤ G := by
  let r (n : ℕ) := ((n:ℤ)*ξ) % (G:ℤ)
  let q (n : ℕ) := ((n:ℤ)*ξ) / (G:ℤ)
  let c (n : ℕ) := ((F:ℤ)*r n) / (G:ℤ)
  have hG' : 0 < (G:ℤ) := by exact_mod_cast hG
  have hF' : 0 < (F:ℤ) := by exact_mod_cast hF
  have hr (n : ℕ) : 0 ≤ r n ∧ r n < (G:ℤ) :=
    ⟨Int.emod_nonneg _ hG'.ne', Int.emod_lt_of_pos _ hG'⟩
  have hmaps : Set.MapsTo c (Finset.range (F+1)) (Finset.Ico (0:ℤ) (F:ℤ)) := by
    intro n _
    exact Finset.mem_Ico.mpr
      ⟨Int.ediv_nonneg (mul_nonneg hF'.le (hr n).1) hG'.le,
        Int.ediv_lt_of_lt_mul hG' (mul_lt_mul_of_pos_left (hr n).2 hF')⟩
  have hcard : (Finset.Ico (0:ℤ) (F:ℤ)).card < (Finset.range (F+1)).card := by
    simp [Int.card_Ico]
  obtain ⟨x, hx, y, hy, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have bracket (n : ℕ) :
      c n*(G:ℤ) ≤ (F:ℤ)*r n ∧ (F:ℤ)*r n < (c n+1)*(G:ℤ) := by
    let v := (F:ℤ)*r n
    have hsum : v % (G:ℤ) + c n*(G:ℤ) = v := Int.emod_add_ediv_mul v G
    have hlo := Int.emod_nonneg v hG'.ne'
    have hhi := Int.emod_lt_of_pos v hG'
    change c n*(G:ℤ) ≤ v ∧ v < (c n+1)*(G:ℤ)
    constructor <;> nlinarith only [hsum, hlo, hhi]
  have bound (x y : ℕ) (hxy : x < y) (hy : y < F+1) (he : c x = c y) :
      ∃ d : ℕ, 0 < d ∧ d ≤ F ∧ ∃ a : ℤ, (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G := by
    refine ⟨y-x, Nat.sub_pos_of_lt hxy, by omega, q y-q x, ?_⟩
    have hxq : r x + q x*(G:ℤ) = x*ξ := Int.emod_add_ediv_mul _ _
    have hyq : r y + q y*(G:ℤ) = y*ξ := Int.emod_add_ediv_mul _ _
    have hd : ((↑(y-x):ℤ)*ξ - (q y-q x)*G) = r y-r x := by
      rw [Nat.cast_sub hxy.le]
      linear_combination hxq - hyq
    obtain ⟨hx₁, hx₂⟩ := bracket x
    obtain ⟨hy₁, hy₂⟩ := bracket y
    rw [← he] at hy₁ hy₂
    rw [hd, ← abs_of_nonneg hF'.le, ← abs_mul]
    apply abs_le.mpr
    constructor <;> nlinarith only [hx₁, hx₂, hy₁, hy₂]
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact bound x y hxy (Finset.mem_range.mp hy) he
  · exact bound y x hyx (Finset.mem_range.mp hx) he.symm

/-- A minimal short denominator separates every nonzero displacement of
at most half its size, for any integer lift of the residue. -/
theorem separated {ξ : ℤ} {G F d : ℕ} {a : ℤ} (hd : 0 < d)
    (hdF : d ≤ F) (ha : (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G)
    (hmin : ∀ n : ℕ, 0 < n → n < d → ∀ b : ℤ, (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-b*G|)
    (h k : ℤ) (hh : h ≠ 0) (hsize : 2*|h| ≤ (d:ℤ)) :
    (G:ℤ) ≤ 2*(d:ℤ)*|h*ξ-k*G| := by
  let r := (d:ℤ)*ξ-a*G
  let s := h*ξ-k*G
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hdF' : (d:ℤ) ≤ F := by exact_mod_cast hdF
  have hlim : 2 * |h| * |r| ≤ G :=
    (mul_le_mul_of_nonneg_right (hsize.trans hdF') (abs_nonneg r)).trans ha
  change (G:ℤ) ≤ 2*(d:ℤ)*|s|
  by_contra! hbad
  have heq : (d:ℤ)*s-h*r = (G:ℤ)*(h*a-(d:ℤ)*k) := by
    dsimp [r, s]
    ring
  have hsmall : |(d:ℤ)*s-h*r| < (G:ℤ) := by
    calc
      _ ≤ |(d:ℤ)*s|+|h*r| := abs_sub _ _
      _ = (d:ℤ)*|s| + |h| * |r| := by rw [abs_mul, abs_mul, abs_of_nonneg hd'.le]
      _ < _ := by nlinarith only [hlim, hbad]
  have hdvd : (G:ℤ) ∣ (d:ℤ)*s-h*r := ⟨_, heq⟩
  have hnabs : ((d:ℤ)*s-h*r).natAbs < G := by
    exact_mod_cast (show (↑(((d:ℤ)*s-h*r).natAbs):ℤ) < (G:ℤ) by
      rwa [Int.natCast_natAbs])
  have hz : (d:ℤ)*s-h*r = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa only [Int.natAbs_natCast] using hnabs)
  have heq' : (d:ℤ)*|s| = |h| * |r| := by
    have h := congrArg abs (sub_eq_zero.mp hz)
    rwa [abs_mul, abs_mul, abs_of_nonneg hd'.le] at h
  have habs : |h| ≤ (d:ℤ) := by linarith only [abs_nonneg h, hsize]
  have his : (F:ℤ)*|s| ≤ G := by
    apply (Int.mul_le_mul_left hd').mp
    calc
      (d:ℤ)*((F:ℤ)*|s|) = (F:ℤ)*((d:ℤ)*|s|) := by ring
      _ = |h| * ((F:ℤ)*|r|) := by rw [heq']; ring
      _ ≤ |h| * G := mul_le_mul_of_nonneg_left ha (abs_nonneg h)
      _ ≤ (d:ℤ)*G := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg _)
  have hh₁ : 0 < h.natAbs := Int.natAbs_pos.mpr hh
  have hh₂ : h.natAbs < d := by
    have hh' : (0:ℤ) < |h| := abs_pos.mpr hh
    have hz' : |h| < (d:ℤ) := by linarith only [hh', hsize]
    rw [← Int.natCast_natAbs] at hz'
    exact_mod_cast hz'
  by_cases hh' : 0 ≤ h
  · have hc : (h.natAbs:ℤ) = h := by rw [Int.natCast_natAbs, abs_of_nonneg hh']
    exact (not_le_of_gt (hmin _ hh₁ hh₂ k)) (by simpa only [hc, s] using his)
  · have hc : (h.natAbs:ℤ) = -h := by
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hh')]
    have hs : (h.natAbs:ℤ)*ξ-(-k)*G = -s := by rw [hc]; dsimp [s]; ring
    exact (not_le_of_gt (hmin _ hh₁ hh₂ (-k))) (by simpa only [hs, abs_neg] using his)

theorem exists_min (ξ : ℤ) {G F : ℕ} (hG : 0 < G) (hF : 0 < F) :
    ∃ d : ℕ, 0 < d ∧ d ≤ F ∧
      (∃ a : ℤ, (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G) ∧
      (∀ n : ℕ, 0 < n → n < d → ∀ a : ℤ, (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-a*G|) ∧
      (∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (d:ℤ) → (G:ℤ) ≤ 2*(d:ℤ)*|h*ξ-k*G|) := by
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ a : ℤ, (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G := by
    obtain ⟨d, hd, _, ha⟩ := boxes ξ hG hF
    exact ⟨d, hd, ha⟩
  let d := Nat.find hex
  obtain ⟨hd, ha⟩ := Nat.find_spec hex
  have hle : d ≤ F := by
    obtain ⟨e, he, hel, ha'⟩ := boxes ξ hG hF
    exact (Nat.find_min' (m:=e) hex ⟨he, ha'⟩).trans hel
  have hmin (n : ℕ) (hn : 0 < n) (hlt : n < d) (a : ℤ) :
      (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-a*G| := by
    refine lt_of_not_ge fun h => ?_
    exact Nat.find_min hex hlt ⟨hn, a, h⟩
  obtain ⟨a, ha⟩ := ha
  exact ⟨d, hd, hle, ⟨a, ha⟩, hmin, separated hd hle ha hmin⟩

end BPSW.GramShortReturn

#check @BPSW.GramShortReturn.boxes
#print axioms BPSW.GramShortReturn.boxes
#check @BPSW.GramShortReturn.separated
#print axioms BPSW.GramShortReturn.separated
#check @BPSW.GramShortReturn.exists_min
#print axioms BPSW.GramShortReturn.exists_min
