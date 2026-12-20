import BPSW.NumberFloor
import BPSW.NumberFee

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.CutoffMenu

namespace BPSW.NumberFrame

variable {s d r m J : ℕ}

noncomputable def cost (s d D₀ J R m : ℕ) (ε : ℝ) :=
  CleanSupply.feeAll (X s m+1) D₀ (Z s d m) (W s m) (W s m) +
    CutoffCarrier.feeAll (X s m+1) (width d) (Z s d m) (bits s m) (W s m) ε +
    (J:ℝ) * (8*s*N s R m : ℕ)

theorem pack {R : ℕ} {δ : ℝ} (p : Parameters s d)
    (hδ : 0 < δ) (hr : 0 < R) (h : (J:ℝ)*(↑(8*s:ℕ):ℝ) ≤ δ/8*R) :
    ∀ᶠ m : ℕ in atTop, (J:ℝ)*(8*s*N s R m : ℕ) ≤ δ/8*X s m/bits s m := by
  filter_upwards [sizes p hr,eventually_ge_atTop 1] with m hh hm
  have hl := (initial p hm).2.1
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < bits s m by omega)),Nat.cast_mul]
  have hu := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (N s R m:ℝ)*bits s m)
  have he := mul_le_mul_of_nonneg_left hh.2.2 (by positivity : 0 ≤ δ/8)
  linarith only [hu,he]

theorem choose {δ : ℝ} (p : Parameters s d) (hδ : 0 < δ) :
    ∃ D₀ : ℕ, ∃ ε : ℝ, 16 ≤ D₀ ∧ 0 < ε ∧ ∀ J : ℕ, ∃ R : ℕ, 0 < R ∧
      ∀ᶠ m : ℕ in atTop, cost s d D₀ J R m ε ≤ δ*X s m/bits s m := by
  have hs : 0 < s := by have := p.wide; have := p.big; omega
  have hp : 0 < P s := by unfold P; positivity
  have hg : 1 ≤ G d := le_add_of_nonneg_right (by positivity)
  obtain ⟨D₀,ε,hd,hε,hD,he⟩ := NumberFee.choose hδ hp hg (width d)
  refine ⟨D₀,ε,hd,hε,?_⟩
  intro J
  obtain ⟨R,hR⟩ := exists_nat_gt ((J:ℝ)*(↑(8*s:ℕ):ℝ)/(δ/8))
  have hr : 0 < R := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hR)
  rw [div_lt_iff₀ (by positivity),mul_comm _ (δ/8)] at hR
  refine ⟨R,hr,?_⟩
  filter_upwards [pack p hδ hr hR.le,growth p (128/δ) 2,
    eventually_ge_atTop 1] with m hn hl hm
  obtain ⟨hw,hb,_,hx⟩ := initial p hm
  have hz : W s m ≤ Z s d m :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (NumberBase.compare p hm).1
  obtain ⟨hlog,hfee,hband⟩ := price p hm
  have hu := Real.log_pos (by exact_mod_cast (show 1 < Z s d m by omega) : (1:ℝ) < Z s d m)
  rw [div_mul_eq_mul_div,div_le_iff₀ hδ,mul_comm _ δ] at hl
  exact NumberFee.bound (by omega : 0 < bits s m) (by omega : 1 ≤ X s m) hw hz
    hδ hε hp hg (by omega : 0 < D₀) hlog hfee
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num : (3528:ℝ) ≤ 7056) hu.le)
      (Nat.cast_nonneg _))).trans hband) hD he hn hl

end BPSW.NumberFrame

#check @BPSW.NumberFrame.pack
#check @BPSW.NumberFrame.choose
#print axioms BPSW.NumberFrame.pack
#print axioms BPSW.NumberFrame.choose
