import BPSW.MomentMass

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentSquare


open BPSW.MomentGrid BPSW.MomentMass
open scoped ComplexConjugate
variable {k r b Z : ℕ}

noncomputable def block (T : Finset (Rows b Z)) (a l : ℤ) (x : Grid k r) : ℂ :=
  ∑ u ∈ T, char x (row k a l u)

noncomputable def next (w : Grid k r → ℝ) (T : Finset (Rows b Z)) (a l : ℤ) :=
  fun x => w x * ‖block T a l x‖^2

theorem sub (x : Grid k r) (y z : Vec k) :
    char x (y-z) = char x y * conj (char x z) := by
  simp only [char,Pi.sub_apply,Int.cast_sub,mul_sub]
  simp only [sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj,Finset.prod_mul_distrib,map_prod]

theorem sum_char {ι : Type} (x : Grid k r) (y : ι → Vec k) (s : Finset ι) :
    char x (∑ i ∈ s, y i) = ∏ i ∈ s, char x (y i) := by
  induction s using Finset.induction_on with
  | empty => simp [char]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,MomentGrid.add,ih]

theorem expansion (x : Grid k r) (a l : ℤ) :
    F Z a l x ^ b = block (Finset.univ : Finset (Rows b Z)) a l x := by
  unfold F block
  rw [Fintype.sum_pow]
  exact Finset.sum_congr rfl fun u _ => (sum_char x _ _).symm

theorem square (T : Finset (Rows b Z)) (a l : ℤ) (x : Grid k r) :
    (↑(‖block T a l x‖^2):ℂ) =
    ∑ uv ∈ T ×ˢ T, char x (row k a l uv.1 - row k a l uv.2) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',Finset.sum_product]
  simp only [block,map_sum,Finset.sum_mul,Finset.mul_sum,sub]
  exact Finset.sum_comm

theorem shift (w : Grid k r → ℝ) (T : Finset (Rows b Z)) (a l : ℤ) (y : Vec k) :
    MomentMass.fourier (next w T a l) y =
    ∑ uv ∈ T ×ˢ T, MomentMass.fourier w (row k a l uv.1 - row k a l uv.2 + y) := by
  unfold MomentMass.fourier next
  rw [Finset.sum_comm (s:=T ×ˢ T)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Complex.ofReal_mul,square,Finset.mul_sum,Finset.sum_mul,MomentGrid.add,mul_assoc]

theorem terminal {w : Grid k r → ℝ} (hw : ∀ x, 0 ≤ w x) (b Z : ℕ) (a l : ℤ) (t : ℕ) :
    H w b Z a l t ≤ (Z:ℝ)^(2*b) * mass w b Z a l := by
  let T := (Finset.univ : Finset (Rows b Z))
  have hall : H w b Z a l t ≤ ∑ x, next w T a l x := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
    change (if _ then _ else _) ≤ ‖block Finset.univ a l x‖^2
    rw [← expansion (b:=b) (Z:=Z),norm_pow,← pow_mul,mul_comm b]
    split
    · exact le_rfl
    · positivity
  have he : (↑(∑ x, next w T a l x):ℂ) = MomentMass.fourier (next w T a l) 0 := by
    simp [MomentMass.fourier,char]
  refine hall.trans ?_
  nth_rw 1 [← Real.norm_of_nonneg (show 0 ≤ ∑ x, next w T a l x from
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _))]
  rw [← Complex.norm_real,he,shift]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _uv ∈ T ×ˢ T, mass w b Z a l := by
      refine Finset.sum_le_sum fun uv _ => ?_
      rw [add_zero]
      exact Finset.single_le_sum (f:=fun y => ‖MomentMass.fourier w y‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_image.mpr ⟨uv,Finset.mem_univ _,rfl⟩)
    _ = _ := by
      simp only [T,Finset.sum_const,Finset.card_product,Finset.card_univ,Rows,
        Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
        show 2*b = b+b by omega,pow_add]

end BPSW.MomentSquare

#check @BPSW.MomentSquare.sub
#check @BPSW.MomentSquare.sum_char
#check @BPSW.MomentSquare.expansion
#check @BPSW.MomentSquare.square
#check @BPSW.MomentSquare.shift
#check @BPSW.MomentSquare.terminal
#print axioms BPSW.MomentSquare.sub
#print axioms BPSW.MomentSquare.sum_char
#print axioms BPSW.MomentSquare.expansion
#print axioms BPSW.MomentSquare.square
#print axioms BPSW.MomentSquare.shift
#print axioms BPSW.MomentSquare.terminal
