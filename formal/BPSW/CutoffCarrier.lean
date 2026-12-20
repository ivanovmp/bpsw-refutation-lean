import BPSW.PrimeProduct
import BPSW.CutoffMass

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffFiber BPSW.CutoffMass
open BPSW.PrimeInput BPSW.PrimeProduct BPSW.PrimeCharge BPSW.MasterCrt

namespace BPSW.CutoffCarrier

variable {J Z j D A X T B H : ℕ} {s : Menu J} {ε Y : ℝ} {u : Supply X T Z X}

theorem tot {F : Finset ℕ} (h : Primes F) :
    modulus F ≤ 2^F.card * (modulus F).totient := by
  induction F using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p F hpf ih =>
    have hp := h _ (Finset.mem_insert_self _ _)
    have hF : Primes F := fun _ hq => h _ (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (modulus F) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hF q hq)).mpr (by rintro rfl; exact hpf hq)
    have he : modulus (insert p F) = p * modulus F := Finset.prod_insert hpf
    rw [he,Finset.card_insert_of_notMem hpf,pow_succ',Nat.totient_mul hc,mul_mul_mul_comm]
    exact Nat.mul_le_mul (PrimeTotient.power hp.isPrimePow) (ih hF)

def prod (Z X i : ℕ) := modulus (large Z X i)

theorem width (h : Window u B H) (hd : H < Z^(D+1)) {i} (hi : i ∈ u.I) :
    (large Z X i).card ≤ D := by
  have hz : 1 ≤ Z := (by decide : 1 ≤ 3).trans (u.ht.trans u.hz)
  have he : Z^(large Z X i).card ≤ prod Z X i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun r hr => (mem_high.mp (Finset.mem_inter.mp hr).2).2.1.le
  by_contra! h'
  exact (not_le.mpr hd) ((Nat.pow_le_pow_right hz h').trans (he.trans (cap h hi)))

theorem fibre (h : Window u B H) (hd : H < Z^(D+1)) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/H) {I : Finset ℕ} (hi : I ⊆ u.I)
    (v : ℕ) (hv : v ∈ I.image (prod Z X)) :
    ((I.filter fun i => prod Z X i = v).card:ℝ) ≤
      (fee X Y * (2:ℝ)^D) * (1/v) := by
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hv
  let m := prod Z X i
  have hm : 0 < m := PrimeProduct.pos Z X i
  have ht := Nat.totient_pos.mpr hm
  have hu : Y ≤ (X:ℝ)/m := hx.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) (Nat.cast_le.mpr (cap h (hi hi'))))
  refine le_trans (single (m-1) hm hy hu ?_) ?_
  · intro l hl
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hl
    have hh := (u.interval _ (hi hl)).1
    refine ⟨u.prime _ (hi hl),by omega,Nat.ModEq.add_right_cancel' 1 ?_⟩
    have hm' : m ∣ l+1 := by
      rw [show m = prod Z X l from he.symm]
      exact (dvd_mul_left _ _).trans (PrimeProduct.divides T Z X l)
    rw [Nat.sub_add_cancel hm]
    exact (Nat.modEq_zero_iff_dvd.mpr hm').trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  have hpr : Primes (large Z X i) := fun _ hr => (mem_high.mp (Finset.mem_inter.mp hr).2).1
  have he : (m:ℝ) ≤ (2:ℝ)^D * m.totient := by
    exact_mod_cast (tot hpr).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (width h hd (hi hi'))))
  have hf : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  change fee X Y / (m.totient:ℝ) ≤ (fee X Y * (2:ℝ)^D) * (1/m)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left he hf

noncomputable def feeAll (X D Z j : ℕ) (Y ε : ℝ) :=
  (fee X Y * (2:ℝ)^D) * (ε * (1 + j * (3528 / Real.log Z))^D)

theorem loss (h : Window u B H) (hd : H < Z^(D+1)) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/H) (hl : s.L^2 ≤ Z) (hj : X ≤ Z*2^j)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε) :
    ((u.I.filter fun i => fails s A (large Z X i)).card:ℝ) ≤ feeAll X D Z j Y ε := by
  let I := u.I.filter fun i => fails s A (large Z X i)
  have hi : I ⊆ u.I := Finset.filter_subset _ _
  have hz := (by decide : 1 < 3).trans_le (u.ht.trans u.hz)
  have hp (r) (hr : r ∈ high Z X) : r.Prime ∧ Z < r ∧ r ≤ Z*2^j := by
    obtain ⟨ha,hb,hc⟩ := mem_high.mp hr
    exact ⟨ha,hb,hc.trans hj⟩
  have he (i) (hh : i ∈ I) : prod Z X i ∈ I.image (prod Z X) := Finset.mem_image_of_mem _ hh
  have hf : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  rw [Finset.card_eq_sum_card_fiberwise he,Nat.cast_sum,feeAll]
  refine (Finset.sum_le_sum (fibre h hd hy hx hi)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (CutoffMass.bound hz hl j hp hs ?_) (by positivity)
  intro v hv
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hv
  exact ⟨large Z X i,Finset.inter_subset_right,width h hd (hi hi'),rfl,
    (Finset.mem_filter.mp hi').2⟩

end BPSW.CutoffCarrier

#check @BPSW.CutoffCarrier.tot
#check @BPSW.CutoffCarrier.width
#check @BPSW.CutoffCarrier.fibre
#check @BPSW.CutoffCarrier.loss
#print axioms BPSW.CutoffCarrier.tot
#print axioms BPSW.CutoffCarrier.width
#print axioms BPSW.CutoffCarrier.fibre
#print axioms BPSW.CutoffCarrier.loss
