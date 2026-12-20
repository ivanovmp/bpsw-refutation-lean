import BPSW.PerronEnvelope
import BPSW.PerronMove
import BPSW.PerronPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronExtract


open BPSW.PerronRight BPSW.PerronDistance BPSW.PerronRect BPSW.PerronEnvelope
variable {b H A C y : ℕ} {w : ℕ → ℂ} {B : ℂ → ℂ} {δ : ℝ} {e : ℕ → ℝ}

structure Setup (b H : ℕ) (δ : ℝ) (w : ℕ → ℂ) (B : ℂ → ℂ) (e : ℕ → ℝ) : Prop where
  data : Data b H (1+1/(b:ℝ)) w B e
  box : PerronMove.Box B (1-δ) (1+1/(b:ℝ)) ((b:ℝ)^300) (3*(b:ℝ)^4)
  size : 2 ≤ b
  range : 0 < H
  top : 2*H ≤ 2^b
  width : 1/(b:ℝ) ≤ δ
  width' : δ ≤ 1/4
  saving : 1000*Real.log b ≤ δ*Real.log H

theorem initial (h : Setup b H δ w B e) (hlo : H ≤ y) (hhi : y ≤ 2*H) :
    2*‖∑ n ∈ Finset.Icc 1 y, w n‖ ≤ (H:ℝ)/(b:ℝ)^242 := by
  let c := 1+1/(b:ℝ)
  let T := (b:ℝ)^300
  have hb := h.size
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc' : c ≤ 2 := by unfold c; linarith only [h.width,h.width']
  have ht : 2*c ≤ T := by
    have hh : (4:ℝ) ≤ (b:ℝ)^2 := by nlinarith
    exact (by linarith : 2*c ≤ (b:ℝ)^2).trans (pow_le_pow_right₀ (by linarith) (by decide))
  have hd : 0 ≤ δ := (by positivity : 0 ≤ 1/(b:ℝ)).trans h.width
  obtain ⟨hl,hu,hr,hlog⟩ := PerronHeight.bounds hb h.range h.top hlo hhi
  have hs := PerronHeight.left (by omega : 0 < b) h.range hlo hhi hd h.saving
  have hm := PerronMove.bound h.box (by linarith only [h.width'])
    (by linarith only [hd,show 1 ≤ 1+1/(b:ℝ) from hc])
    (by linarith only [h.width,h.width']) (by positivity) (by positivity) hl hs hr
  have he := total h.data hc hc' ht hu hr hlog
  let v := vert (line B y) c T
  let s := ∑ n ∈ Finset.Icc 1 y, w n
  let p := (2:ℂ)*↑Real.pi
  have hi : ‖s‖ ≤ ‖v‖ + ‖v - s*p‖ := by
    have hh := norm_sub_le v (v-s*p)
    rw [sub_sub_cancel,norm_mul] at hh
    refine le_trans (le_mul_of_one_le_right (norm_nonneg _) ?_) hh
    unfold p
    rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    linarith only [Real.two_le_pi]
  refine le_trans ?_ (PerronPrice.bound (H := H) hb)
  refine mul_le_mul_of_nonneg_left (hi.trans (add_le_add (hm.trans_eq ?_) he)) (by norm_num)
  rw [← mul_assoc (3*(b:ℝ)^4) 32]

theorem bound (h : Setup b H δ w B e) (hlo : H ≤ A) (hac : A < C) (hhi : C ≤ 2*H) :
    ‖∑ n ∈ Finset.Ioc A C, w n‖ ≤ (H:ℝ)/(b:ℝ)^242 := by
  have he : Finset.Ioc A C = Finset.Icc 1 C \ Finset.Icc 1 A := by
    ext n
    simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have hu : Finset.Icc 1 A ⊆ Finset.Icc 1 C := Finset.Icc_subset_Icc le_rfl hac.le
  rw [he,Finset.sum_sdiff_eq_sub hu]
  refine (norm_sub_le _ _).trans ?_
  linarith only [initial h (hlo.trans hac.le) hhi,initial h hlo (hac.le.trans hhi)]

end BPSW.PerronExtract

#check @BPSW.PerronExtract.initial
#check @BPSW.PerronExtract.bound
#print axioms BPSW.PerronExtract.initial
#print axioms BPSW.PerronExtract.bound
