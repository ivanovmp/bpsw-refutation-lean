import BPSW.MinorLayer

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorMask


open BPSW.MinorCount BPSW.MinorKernel BPSW.MinorCell BPSW.MinorLayer BPSW.PairOverlap
variable {b N k v y L V : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

abbrev Mask := ℕ → ℕ → Pair → ℝ

noncomputable def coeff (S T : Finset ℕ) (D B : ℕ → ℝ) (f : Mask) : Coeff :=
  fun a c z => ∑ p ∈ layer a c S T D B z, (wt D B p:ℂ) * (f a c p:ℂ)

noncomputable def combine (b : ℕ) (f : ℕ → Mask) : Mask :=
  fun a c p => ∑ i ∈ Finset.range b, f i a c p

def Cheap (b Y L V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) (f : Mask) : Prop :=
  ∀ ac ∈ good A, ∀ z ∈ window Y,
    (∑ p ∈ layer ac.1 ac.2 S T D B z, |1 - f ac.1 ac.2 p|) ≤
      2*(L:ℝ)*V/Y/b^216

def Cover (b Y L V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∃ f : ℕ → Mask, Cheap b Y L V A S T D B (combine b f) ∧
    ∀ i ∈ Finset.range b, ‖MinorLayer.sum b Y A (coeff S T D B (f i))‖ ≤
      238*(L:ℝ)*V*Y/b^16

theorem weight (h : Box b N k v y L V S T D B) {a c : ℕ} {z : ℤ} {p : Pair}
    (hp : p ∈ layer a c S T D B z) : |wt D B p| ≤ (b:ℝ)^8 := by
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  obtain ⟨hu,hn⟩ := Finset.mem_product.mp h1
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp h2
  unfold wt
  rw [abs_mul,show (8:ℕ) = 4+4 by decide,pow_add]
  exact mul_le_mul (h.size _ hu _ hn) (h.size _ hr _ hs) (abs_nonneg _) (by positivity)

theorem loss (h : Box b N k v y L V S T D B) (hb : 1 ≤ b)
    (ha : ∀ a ∈ A, 2^y ≤ a ∧ a < 2*2^y) {f : Mask}
    (hf : Cheap b (2^y) L V A S T D B f) :
    ‖MinorLayer.sum b (2^y) A (raw S T D B) -
      MinorLayer.sum b (2^y) A (coeff S T D B f)‖ ≤
        32*(L:ℝ)*V*(↑(2^y:ℕ):ℝ)/b^16 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  let Y : ℝ := ↑(2^y:ℕ)
  have hY : 0 < Y := by unfold Y; positivity
  refine (MinorLayer.loss (E:=(b:ℝ)^8 * (2*(L:ℝ)*V/Y/b^216)) hb
    (by positivity) (MinorKernel.modulus h) ha (by positivity) ?_).trans_eq ?_
  · intro ac hac z hz
    unfold raw coeff
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (hf ac hac z hz) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp' => ?_
    rw [← mul_one_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (weight h hp') (abs_nonneg _)
  · change Y^2 * (16*(b:ℝ)^192 * (b^8*(2*L*V/Y/b^216))) = 32*L*V*Y/b^16
    field_simp
    ring

theorem add (S T A : Finset ℕ) (D B : ℕ → ℝ) (b Y : ℕ) (f : ℕ → Mask) :
    MinorLayer.sum b Y A (coeff S T D B (combine b f)) =
    ∑ i ∈ Finset.range b, MinorLayer.sum b Y A (coeff S T D B (f i)) := by
  unfold MinorLayer.sum coeff combine
  rw [Finset.sum_comm (s:=Finset.range b)]
  refine Finset.sum_congr rfl fun ac _ => ?_
  rw [Finset.sum_comm (s:=Finset.range b)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem fee {X t : ℝ} (h : 32 ≤ t) (hx : 0 ≤ X) :
    32*X/t^16 + t*(238*X/t^16) ≤ X/t^10/4 := by
  have ht : 0 < t := by linarith
  have hh : 128 + t * 952 ≤ t^6 := by
    have hu : 1024 ≤ t^2 := by nlinarith
    have hp : t^3 ≤ t^6 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hu ht.le]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh hx]

theorem minor (h : Box b N k v y L V S T D B) (hb : 32 ≤ b)
    (ha : ∀ a ∈ A, 2^y ≤ a ∧ a < 2*2^y) (hc : Cover b (2^y) L V A S T D B) :
    ArcTask.minor b N (2^y) A S T D B := by
  obtain ⟨f,hf,hs⟩ := hc
  let Y := (2:ℕ)^y
  let g := MinorLayer.sum b Y A (coeff S T D B (combine b f))
  have hg : ‖g‖ ≤ (b:ℝ) * (238*L*V*Y/b^16) := by
    unfold g
    rw [add]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hs).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change ‖ArcSums.total (Finset.univ \ U b Y) Y (good A) S T D B‖ ≤ _
  rw [total_eq]
  refine (norm_le_norm_sub_add _ g).trans ((add_le_add (loss h (by omega) ha hf) hg).trans ?_)
  have hl : (L:ℝ)*V ≤ N := by exact_mod_cast h.high
  refine le_trans ?_ (show ((L:ℝ)*V*Y)/b^10/4 ≤ (N:ℝ)*Y/b^10/4 by gcongr)
  simpa only [mul_assoc] using fee (t:=(b:ℝ)) (X:=(L:ℝ)*V*Y)
    (by exact_mod_cast hb) (by positivity)

end BPSW.MinorMask

#check @BPSW.MinorMask.weight
#check @BPSW.MinorMask.loss
#check @BPSW.MinorMask.add
#check @BPSW.MinorMask.fee
#check @BPSW.MinorMask.minor
#print axioms BPSW.MinorMask.weight
#print axioms BPSW.MinorMask.loss
#print axioms BPSW.MinorMask.add
#print axioms BPSW.MinorMask.fee
#print axioms BPSW.MinorMask.minor
