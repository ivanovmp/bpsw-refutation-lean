import BPSW.MinorSieveSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorScaledRows


open BPSW.MinorSieveError

def denoms (V e : ℕ) := Finset.Ioc (V/e) (2*V/e)
def rows (V e : ℕ) :=
  (denoms V e ×ˢ Finset.Icc 1 (2*V/e)).filter fun x => x.2 < x.1

variable {V e : ℕ} {B : ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ}

theorem mem (he : 0 < e) (x : ℕ × ℕ) :
    x ∈ rows V e ↔ V < e*x.1 ∧ e*x.1 ≤ 2*V ∧ 0 < x.2 ∧ x.2 < x.1 := by
  simp only [rows,denoms,Finset.mem_filter,Finset.mem_product,Finset.mem_Ioc,Finset.mem_Icc]
  rw [Nat.div_lt_iff_lt_mul he,Nat.le_div_iff_mul_le he,mul_comm x.1 e]
  have hh : x.2 ≤ 2*V/e ↔ x.2*e ≤ 2*V := Nat.le_div_iff_mul_le he
  rw [hh]
  rw [mul_comm e x.1]
  constructor
  · omega
  · rintro ⟨hl,hu,hp,hx⟩
    exact ⟨⟨⟨hl,hu⟩,hp,(Nat.mul_le_mul_right e hx.le).trans hu⟩,hx⟩

theorem rows_sum (V e : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ rows V e, f x =
      ∑ s ∈ denoms V e, ∑ d ∈ Finset.Ico 1 s, f (s,d) := by
  rw [rows,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hh := (Finset.mem_Ioc.mp hs).2
  have h : (Finset.Icc 1 (2*V/e)).filter (fun d => d < s) = Finset.Ico 1 s := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [← h,Finset.sum_filter]

noncomputable def term (V e : ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) (x : ℕ × ℕ) : ℝ :=
  ((e:ℝ)/V)*(1/(x.1:ℝ))*B x.1 x.2*F (((e:ℝ)*x.1)/V) ((x.2:ℝ)/x.1)

noncomputable def mass (V e : ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∑ x ∈ rows V e, term V e B F x

def scale (e : ℕ) (x : ℕ × ℕ) := (e*x.1,e*x.2)

theorem rescale (he : 0 < e) (hs : ∀ s d, B (e*s) (e*d) = B s d)
    (V : ℕ) (F : ℝ → ℝ → ℝ) (x : ℕ × ℕ) :
    term V 1 B F (scale e x) = weight e * term V e B F x := by
  have hn : (e:ℝ) ≠ 0 := by positivity
  simp only [term,scale,weight,hs,Nat.cast_one,one_mul,Nat.cast_mul,mul_div_mul_left _ _ hn]
  field_simp

theorem multiple (he : 0 < e) (hs : ∀ s d, B (e*s) (e*d) = B s d)
    (V : ℕ) (F : ℝ → ℝ → ℝ) :
    (∑ x ∈ rows V 1, if e ∣ x.1.gcd x.2 then term V 1 B F x else 0) =
      weight e * mass V e B F := by
  have h : (rows V 1).filter (fun x => e ∣ x.1.gcd x.2) = (rows V e).image (scale e) := by
    ext x
    simp only [Finset.mem_filter,mem (by decide : 0 < 1),one_mul,Nat.dvd_gcd_iff,
      Finset.mem_image,mem he]
    constructor
    · rintro ⟨⟨hl,hu,hp,hx⟩,⟨s,hs⟩,⟨d,hd⟩⟩
      simp only [hs,hd] at hl hu hp hx
      have hdpos : 0 < d := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hp
      exact ⟨(s,d),⟨hl,hu,hdpos,Nat.lt_of_mul_lt_mul_left hx⟩,
        Prod.ext hs.symm hd.symm⟩
    · rintro ⟨y,⟨hl,hu,hp,hx⟩,rfl⟩
      exact ⟨⟨hl,hu,Nat.mul_pos he hp,Nat.mul_lt_mul_of_pos_left hx he⟩,
        dvd_mul_right _ _,dvd_mul_right _ _⟩
  have hi : Function.Injective (scale e) := by
    intro x y hxy
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left he (congrArg Prod.fst hxy))
      (Nat.eq_of_mul_eq_mul_left he (congrArg Prod.snd hxy))
  rw [← Finset.sum_filter,h,Finset.sum_image hi.injOn,mass,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => rescale he hs V F x

end BPSW.MinorScaledRows

#check @BPSW.MinorScaledRows.mem
#check @BPSW.MinorScaledRows.rows_sum
#check @BPSW.MinorScaledRows.rescale
#check @BPSW.MinorScaledRows.multiple
#print axioms BPSW.MinorScaledRows.mem
#print axioms BPSW.MinorScaledRows.rows_sum
#print axioms BPSW.MinorScaledRows.rescale
#print axioms BPSW.MinorScaledRows.multiple
