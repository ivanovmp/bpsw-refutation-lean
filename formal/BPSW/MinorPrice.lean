import BPSW.MinorMenu
import BPSW.MinorNumbers

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPrice


open BPSW.MinorFilter BPSW.MinorMenu BPSW.MinorArray BPSW.TagChoice BPSW.BandFamily BPSW.BandGrid
variable {J b m y : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

private theorem frac {a d k : ℕ} (hd : 0 < d) (hb : 1 ≤ b) (h : a*b^230 ≤ k*d) :
    (a:ℝ)*(4/d) ≤ 4*k/(b:ℝ)^230 := by
  have hh : (a:ℝ)*b^230 ≤ (k:ℝ)*d := by exact_mod_cast h
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem price_le {ι κ τ : Type} [Fintype ι] (A : Menu ι κ τ)
    (hb : 8+4*Fintype.card ι ≤ b) (hd : 0 < A.den) (hs : ∀ i, 0 < A.scale i)
    (hf : A.picks.card*b^230 ≤ 2*A.den)
    (hp : ∀ i, (A.pairs i).card*b^230 ≤ A.scale i) :
    price A ≤ 1/(b:ℝ)^218 := by
  have hb' : 1 ≤ b := by omega
  calc
    _ ≤ 4*(↑(2:ℕ):ℝ)/b^230 + ∑ _i : ι, 4*(↑(1:ℕ):ℝ)/b^230 :=
      add_le_add (frac hd hb' hf) (Finset.sum_le_sum fun i _ =>
        frac (hs i) hb' (by simpa only [one_mul] using hp i))
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,← add_div,
        div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_ofNat,Nat.cast_one]
      have ht : 8 + 4*(Fintype.card ι:ℝ) ≤ b := by exact_mod_cast hb
      have hh := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (b:ℝ)^218)
      have he := pow_le_pow_right₀ (by exact_mod_cast hb' : (1:ℝ) ≤ b) (by decide : 219 ≤ 230)
      rw [show 219 = 218+1 by rfl,pow_succ] at he
      linarith only [he,hh]

theorem cost (h : Family J b I P) (hb : 8+4*J ≤ b) (hm : m+1 ≤ b)
    (hf : b^J * 2^((y+4)/5) * b^230 ≤ 2 * 2^((7*y+9)/10))
    (hp : ∀ i : ↥I, (b^J*(MinorTrial.lowerSet I P i).card)^2 * b^230 ≤ 2^lo J b i.val)
    (A : Arr I P (m+1)) :
    price (data J b y A) ≤ 1/(b:ℝ)^218 := by
  have hc : Fintype.card (Pick I (m+1)) ≤ b^J := by
    simp only [Pick,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,h.card]
    exact Nat.pow_le_pow_left hm _
  refine price_le _ (by rwa [Fintype.card_coe,h.card])
    (by change 0 < 2^((7*y+9)/10); positivity)
    (fun i => by change 0 < 2^lo J b i.val; positivity) ?_ ?_
  · refine le_trans ?_ hf
    simp only [data,Finset.card_product,Finset.card_univ,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  intro i
  have ht : (trial A i).card ≤ b^J*(MinorTrial.lowerSet I P i).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_univ]
    exact Nat.mul_le_mul_right _ hc
  refine le_trans (Nat.mul_le_mul_right _ ?_) (hp i)
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,sq]
  exact Nat.mul_le_mul ht ht

end BPSW.MinorPrice

#check @BPSW.MinorPrice.price_le
#check @BPSW.MinorPrice.cost
#print axioms BPSW.MinorPrice.price_le
#print axioms BPSW.MinorPrice.cost
