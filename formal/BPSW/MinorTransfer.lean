import BPSW.MinorIdentity
import BPSW.MinorBilinear

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorTransfer


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open BPSW.MinorVector BPSW.MinorAction BPSW.MinorFactor BPSW.MinorReturn

noncomputable def ret (F : Tests I P (m+1)) (r : ℕ → Tags I P)
    (b y i L V q : ℕ) :=
  moment (vertices I P (m+1) (2^i*2^y*L) L V)
    (K F r b (2^y) i (tags I P y) (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V))) pos
    (MinorFactor.mass I P (m+1)) q

private theorem scale {x : ℂ} {d Y : ℕ} (hV : 0 ≤ MinorProb.V I P)
    (ht : MinorProb.V I P ≤ b) (hb : 1 ≤ b) (hd : 0 < d)
    (hh : ‖x‖ ≤ 64*↑(d*Y*L:ℕ)*V/(b:ℝ)^18) :
    ‖(↑((MinorProb.V I P)^2/(d:ℝ)):ℂ)*x‖ ≤ 238*(L:ℝ)*V*Y/b^16 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hV ht 2)
    (by positivity : 0 ≤ (d:ℝ))) hh (norm_nonneg _) (by positivity)).trans ?_
  push_cast
  calc
    _ = 64*(L:ℝ)*V*Y/b^16 := by field_simp
    _ ≤ _ := by gcongr; norm_num

theorem transfer (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (ht : MinorProb.V I P ≤ b) (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) {j : ℕ} (hn : 32 ≤ 2*2^j)
    (hp : (2^i*2^y)^2 ≤ 2^(2*2^j))
    (hm : ret F r b y i L V (2^j)*(b:ℝ)^(26*(2*2^j)) ≤ 16*↑(2^i*2^y*L:ℕ)*V) :
    ‖MinorLayer.sum b (2^y) (tags I P y) (MinorMask.coeff S T D B (MinorPieces.piece F r i))‖ ≤
      238*(L:ℝ)*V*↑(2^y:ℕ)/b^16 := by
  let U := 2^i*2^y*L
  let E := vertices I P (m+1) U L V
  have hv' := zero_lt_one.trans_le (MinorVertex.one_le hf)
  obtain ⟨_,_,hl,hV⟩ := limits h
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  obtain ⟨G,hG⟩ := MinorVector.const h hf (by omega) hW (m+1) U
  have hB (p) (hp : p ∈ E.image pos) : ‖G p‖ ≤ (b:ℝ)^4 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    rw [← hG x hx]
    exact MinorVector.size h _
  have he := MinorVertex.energy (m:=m+1) (U:=U) (L:=L) (V:=V) hf (vec S T D B)
    (fun x _ => MinorVector.size h x)
  rw [MinorIdentity.identity h hf hg hb hv hr]
  refine scale hv'.le ht hb (by positivity) ?_
  exact MinorBilinear.bound (MinorGeometry.geometry hf hr (by positivity) _ _ _ _ _ _ _)
    (MinorGraph.symm _ _ _ _ _ _ _ _ _) (by unfold MinorFactor.mass; positivity) hb hV hn
    (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) hp hG hB he he hm

end BPSW.MinorTransfer

#check @BPSW.MinorTransfer.transfer
#print axioms BPSW.MinorTransfer.transfer
