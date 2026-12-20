import BPSW.MinorProb
import BPSW.MinorAction

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.BandFamily BPSW.MinorArray

namespace BPSW.MinorVertex

abbrev Vertex (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) :=
  Arr I P m × ℕ × ℕ

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

def pos (x : Vertex I P m) := (total x.1 * x.2.1, x.2.2)

noncomputable def vertices (I : Finset ℕ) (P : ℕ → Finset ℕ) (m U L V : ℕ) : Finset (Vertex I P m) :=
  (Finset.univ ×ˢ (Finset.Ioc L (2*L) ×ˢ Finset.Ioc V (2*V))).filter fun x =>
    MinorArray.Unique x.1 ∧ (pos x).1.Coprime (pos x).2 ∧ U ≤ (pos x).1 ∧ (pos x).1 ≤ 16*U

theorem one_le {J b : ℕ} (hf : Family J b I P) : 1 ≤ MinorProb.V I P := by
  exact Finset.one_le_prod fun i hi => (hf.size i hi).1

private theorem total_pos {J b : ℕ} (hf : Family J b I P) (A : Arr I P m) : 0 < total A := by
  exact Finset.prod_pos fun j _ =>
    TagChoice.positive (fun i hi p hp => (Finset.mem_filter.mp (hf.band i hi hp)).2) (A j)

theorem energy {J b U L V : ℕ} (hf : Family J b I P) (f : Vertex I P m → ℂ)
    (h : ∀ x ∈ vertices I P m U L V, ‖f x‖ ≤ (b:ℝ)^4) :
    MinorAction.energy (vertices I P m U L V) (1/(MinorProb.V I P)^m) f ≤
      16*(U:ℝ)*V*(b:ℝ)^8 := by
  let box := Finset.Ioc L (2*L) ×ˢ Finset.Ioc V (2*V)
  let row (A : Arr I P m) := box.filter fun p =>
    MinorArray.Unique A ∧ (pos (A,p)).1.Coprime (pos (A,p)).2 ∧
      U ≤ (pos (A,p)).1 ∧ (pos (A,p)).1 ≤ 16*U
  let w : ℝ := 1/(MinorProb.V I P)^m
  let K : ℝ := 16*(U:ℝ)*V*(b:ℝ)^8
  have hw : 0 ≤ w := div_nonneg zero_le_one (pow_nonneg (zero_le_one.trans (one_le hf)) _)
  have hmem (A : Arr I P m) (p : ℕ × ℕ) (hp : p ∈ row A) : (A,p) ∈ vertices I P m U L V := by
    obtain ⟨hb, hg⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩, hg⟩
  have hcard (A : Arr I P m) : (row A).card ≤ (16*U/total A)*V := by
    have hsub : row A ⊆ Finset.Icc 1 (16*U/total A) ×ˢ Finset.Ioc V (2*V) := by
      intro p hp
      obtain ⟨hb, hg⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hb
      have hl := (Finset.mem_Ioc.mp hu).1
      have hlo : 1 ≤ p.1 := by omega
      have hhi : total A * p.1 ≤ 16*U := hg.2.2.2
      have hdiv : p.1 ≤ 16*U/total A :=
        (Nat.le_div_iff_mul_le (total_pos hf A)).mpr (by rwa [Nat.mul_comm])
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hdiv⟩, hv⟩
    calc
      _ ≤ (Finset.Icc 1 (16*U/total A) ×ˢ Finset.Ioc V (2*V)).card :=
        Finset.card_le_card hsub
      _ = _ := by rw [Finset.card_product, Nat.card_Icc, Nat.card_Ioc, Nat.add_sub_cancel,
        show 2*V-V = V by omega]
  have hreal (A : Arr I P m) : ((row A).card : ℝ) ≤ 16*(U:ℝ)*V/(total A:ℝ) := by
    have hcount : (row A).card * total A ≤ 16*U*V := calc
      _ ≤ (16*U/total A)*V*total A := Nat.mul_le_mul_right _ (hcard A)
      _ = (16*U/total A)*total A*V := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have hpos : (0 : ℝ) < (total A : ℝ) := by exact_mod_cast (total_pos hf A)
    exact (le_div_iff₀ hpos).mpr (by exact_mod_cast hcount)
  have hrow (A : Arr I P m) :
      (∑ p ∈ row A, ‖f (A,p)‖^2) ≤ (16*(U:ℝ)*V/(total A:ℝ))*(b:ℝ)^8 := by
    calc
      _ ≤ ∑ _p ∈ row A, (b:ℝ)^8 := by
        apply Finset.sum_le_sum
        intro p hp
        exact (pow_le_pow_left₀ (norm_nonneg _) (h _ (hmem A p hp)) 2).trans_eq
          (pow_mul (b:ℝ) 4 2).symm
      _ = ((row A).card : ℝ)*(b:ℝ)^8 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hreal A) (by positivity)
  have hsum : (∑ x ∈ vertices I P m U L V, ‖f x‖^2) =
      ∑ A : Arr I P m, ∑ p ∈ row A, ‖f (A,p)‖^2 := by
    simp only [vertices, row, box, Finset.sum_filter, Finset.sum_product]
  calc
    _ = w * ∑ A : Arr I P m, ∑ p ∈ row A, ‖f (A,p)‖^2 := congrArg (w * ·) hsum
    _ ≤ w * ∑ A : Arr I P m, (16*(U:ℝ)*V/(total A:ℝ))*(b:ℝ)^8 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => hrow A) hw
    _ = ∑ A : Arr I P m, K * MinorProb.prob A := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      dsimp only [w, K, MinorProb.prob]
      rw [← div_div]
      simp only [div_eq_mul_inv, one_mul]
      ac_rfl
    _ = _ := by rw [← Finset.mul_sum, MinorProb.mass hf m, mul_one]

end BPSW.MinorVertex

#check @BPSW.MinorVertex.pos
#check @BPSW.MinorVertex.vertices
#check @BPSW.MinorVertex.one_le
#check @BPSW.MinorVertex.energy
#print axioms BPSW.MinorVertex.one_le
#print axioms BPSW.MinorVertex.energy
