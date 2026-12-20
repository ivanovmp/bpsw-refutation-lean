import BPSW.MinorCase
import BPSW.MinorMenuScore
import BPSW.MinorProbeCuts

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAngleTest


open BPSW.MinorCase BPSW.MinorTemplate

open BPSW.MinorRoot BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorNormal
open BPSW.MinorPlace BPSW.MinorPower

open BPSW.MinorLine BPSW.MinorCompanion BPSW.MinorScore
abbrev Loc (d : Data) := Place d.I d.P (width d.b+1)

noncomputable def mate (z : Vec) : Vec :=
  if h : primitive z then (MinorCompanion.exists_companion z h).choose else (0,0)

def testAt (d : Data) (a : Loc d) (r : ℝ) :=
  MinorFilter.OK (MinorMenu.data 8000 d.b d.y a.1)
    (fun j Q => MinorFiniteProbe.probe a.2 (mate a.2) j Q r)

theorem legal (d : Data) (a : Loc d) :
    MinorFilter.Legal (MinorMenu.data 8000 d.b d.y a.1) (2^n d.b) := by
  apply MinorMenu.legal d.hf d.hy
  refine le_trans (Nat.mul_le_mul_right _ ?_) d.short
  rw [← MinorCase.size]
  omega

theorem cuts (d : Data) (a : Loc d) : Cuts (testAt d a) (2^(3*n d.b+4)) := by
  have hn := (MinorBudget.base d.hb).1
  have ht : Fintype.card ↥d.I+1 ≤ 2^(n d.b) := by
    rw [Fintype.card_coe,d.hf.card]
    exact le_trans (by decide : 8000+1 ≤ 2^32) (Nat.pow_le_pow_right (by decide) hn)
  apply MinorScore.weaken (MinorMenuScore.cuts (legal d a)
    (MinorFiniteProbe.probe a.2 (mate a.2)) (fun _ hj Q => MinorProbeCuts.cuts _ _ hj Q))
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)) ?_
  rw [show (16:ℕ) = 2^4 by decide,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem test (d : Data) (a : Loc d) (ha : primitive a.2)
    {u c s k : ℤ} (he : u*k-s*c = 1) (hs : 0 < s) (hk : 0 ≤ k) (hu : k ≤ s)
    (ht : 1/2 ≤ tau a.2 ((k:ℝ)/s)) (hbig : ↑(2^n d.b:ℕ) < dot s k a.2) :
    MinorAngular.check 8000 d.b d.y s k a.1 a.2 ↔ testAt d a ((k:ℝ)/s) := by
  have hm : mate a.2 = (exists_companion a.2 ha).choose := dif_pos ha
  obtain ⟨hdet,hw⟩ := (exists_companion a.2 ha).choose_spec
  rw [← hm] at hdet hw
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have h1 : 0 ≤ (k:ℝ)/s := div_nonneg (by exact_mod_cast hk) hs'.le
  have h2 : (k:ℝ)/s ≤ 1 := (div_le_one hs').mpr (by exact_mod_cast hu)
  obtain ⟨hlo,hhi⟩ := hw _ h1 h2 ht
  apply MinorMenuScore.congr (legal d a)
  rintro ⟨j,Q⟩ h
  obtain ⟨hj,hq⟩ := Finset.mem_product.mp h
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  have hp : 0 < (j,Q).2 := by
    rcases Finset.mem_insert.mp hq with hh|hh
    · exact hh.symm ▸ (legal d a).pos
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
    exact hi ▸ (legal d a).size i
  exact MinorFiniteProbe.bad_iff he hs hdet hj hp
    (lt_of_le_of_lt (Int.ofNat_le.mpr hj') hbig) hlo hhi

end BPSW.MinorAngleTest

#check @BPSW.MinorAngleTest.legal
#check @BPSW.MinorAngleTest.cuts
#check @BPSW.MinorAngleTest.test
#print axioms BPSW.MinorAngleTest.legal
#print axioms BPSW.MinorAngleTest.cuts
#print axioms BPSW.MinorAngleTest.test
