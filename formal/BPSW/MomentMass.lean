import BPSW.MomentGrid

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentMass


open BPSW.MomentGrid
variable {k r b Z : ℕ}

def K (k : ℕ) := ∑ i : Fin k, (i.val+1)
def Km (k : ℕ) := ∑ i : Fin k, (k-(i.val+1))

theorem degrees (k : ℕ) : K k + Km k = k^2 := by
  unfold K Km
  rw [← Finset.sum_add_distrib]
  have e (i : Fin k) : i.val+1+(k-(i.val+1)) = k := by omega
  simp only [e,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,sq]

abbrev Rows (b Z : ℕ) := Fin b → Fin Z

def row (k : ℕ) (a l : ℤ) (x : Rows b Z) : Vec k :=
  ∑ i, p k (a + l * (x i).val)

noncomputable def diffs (k b Z : ℕ) (a l : ℤ) : Finset (Vec k) :=
  Finset.univ.image fun z : Rows b Z × Rows b Z => row k a l z.1 - row k a l z.2

noncomputable def F (Z : ℕ) (a l : ℤ) (x : Grid k r) : ℂ :=
  ∑ n : Fin Z, char x (p k (a+l*n.val))

noncomputable def fourier (w : Grid k r → ℝ) (y : Vec k) :=
  ∑ x, (w x:ℂ) * char x y

noncomputable def mass (w : Grid k r → ℝ) (b Z : ℕ) (a l : ℤ) :=
  ∑ y ∈ diffs k b Z a l, ‖fourier w y‖

noncomputable def H (w : Grid k r → ℝ) (b Z : ℕ) (a l : ℤ) (t : ℕ) :=
  ∑ x : Grid k r, w x * (if (Z:ℝ) / 2^t ≤ ‖F Z a l x‖ then ‖F Z a l x‖^(2*b) else 0)

theorem F_top (x : Grid k r) : F (2^r) 1 1 x = value x := by
  refine Finset.sum_bij' (fun n _ => n.val+1)
    (fun n hn => (⟨n-1,by have := Finset.mem_Ioc.mp hn; omega⟩:Fin (2^r)))
    (fun n _ => Finset.mem_Ioc.mpr ⟨by omega,n.isLt⟩) (fun _ _ => Finset.mem_univ _)
    (fun n _ => Fin.ext (by simp)) (fun n hn => Nat.sub_add_cancel (Finset.mem_Ioc.mp hn).1) ?_
  intro n _
  simp [add_comm]

theorem card (k r : ℕ) :
    Fintype.card (Grid k r) = 2^(2*k*k)*(2^r)^K k := by
  unfold Grid
  rw [Fintype.card_pi]
  simp only [ZMod.card,size,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Finset.prod_pow_eq_pow_sum,← pow_mul,K,Finset.mul_sum]

private theorem range_row (x : Rows b (2^r)) (i : Fin k) :
    0 ≤ row k 1 1 x i ∧ row k 1 1 x i ≤ (b:ℤ)*((2:ℤ)^r)^(i.val+1) := by
  simp only [row,Finset.sum_apply,p,one_mul]
  constructor
  · exact Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ _j : Fin b, ((2:ℤ)^r)^(i.val+1) := by
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) ?_ _
      have h : (x j).val + 1 ≤ 2^r := (x j).isLt
      rw [add_comm]
      exact_mod_cast h
    _ = _ := by simp

theorem fourier_zero (hb : b < 2^(2*k)) {y : Vec k}
    (hy : y ∈ diffs k b (2^r) 1 1) (hne : y ≠ 0) :
    fourier (fun _ : Grid k r => 1) y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change y i ≠ 0 at hi
  have hr : |y i| < (size k r (i.val+1):ℤ) := by
    obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp hy
    have hu := range_row u i
    have hv := range_row v i
    have h : (b:ℤ)*((2:ℤ)^r)^(i.val+1) < (size k r (i.val+1):ℤ) := by
      unfold size
      push_cast
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hb) (by positivity)
    rw [Pi.sub_apply]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hn : (y i:ZMod (size k r (i.val+1))) ≠ 0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    apply hr.not_ge
    apply Int.le_of_dvd (abs_pos.mpr hi)
    rcases abs_choice (y i) with h | h
    · rwa [h]
    · rwa [h,dvd_neg]
  simp only [fourier,Complex.ofReal_one,one_mul,char]
  rw [← Fintype.prod_sum (fun j : Fin k => fun x : ZMod (size k r (j.val+1)) =>
    ZMod.stdAddChar (x * (y j:ZMod (size k r (j.val+1)))))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa only [if_neg hn,Nat.cast_zero] using
    AddChar.sum_mulShift (y i:ZMod (size k r (i.val+1))) (ZMod.isPrimitive_stdAddChar _)

theorem mass_top (hb : b < 2^(2*k)) :
    mass (fun _ : Grid k r => 1) b (2^r) 1 1 ≤ (Fintype.card (Grid k r) : ℝ) := by
  unfold mass
  rw [Finset.sum_eq_single (0 : Vec k)]
  · simp [fourier,char]
  · exact fun y hy h => by rw [fourier_zero hb hy h,norm_zero]
  · intro hn
    exact (hn (Finset.mem_image.mpr ⟨(fun _ => ⟨0,by positivity⟩,fun _ => ⟨0,by positivity⟩),
      Finset.mem_univ _,sub_self _⟩)).elim

end BPSW.MomentMass

#check @BPSW.MomentMass.degrees
#check @BPSW.MomentMass.F_top
#check @BPSW.MomentMass.card
#check @BPSW.MomentMass.fourier_zero
#check @BPSW.MomentMass.mass_top
#print axioms BPSW.MomentMass.degrees
#print axioms BPSW.MomentMass.F_top
#print axioms BPSW.MomentMass.card
#print axioms BPSW.MomentMass.fourier_zero
#print axioms BPSW.MomentMass.mass_top
