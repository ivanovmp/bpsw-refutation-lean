import BPSW.MinorLine

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramBasis


open MinorLine

def num (Δ : ℕ) (x y : Vec) := det x y / (Δ:ℤ)

def point (W V : Vec) (i j : ℤ) : Vec :=
  (i*W.1+j*V.1,i*W.2+j*V.2)

variable {Δ : ℕ} {x y W V z : Vec}

theorem mul_num (h : (Δ:ℤ) ∣ det x y) : (Δ:ℤ)*num Δ x y = det x y :=
  Int.mul_ediv_cancel' h

theorem neg_num (hΔ : 0 < Δ) (h : (Δ:ℤ) ∣ det x y) : num Δ y x = -num Δ x y := by
  have he : det y x = -det x y := by unfold det; ring
  apply mul_left_cancel₀ (show (Δ:ℤ) ≠ 0 by positivity)
  rw [mul_num (he.symm ▸ dvd_neg.mpr h),mul_neg,mul_num h,he]

theorem point_num (hΔ : 0 < Δ) (hx : (Δ:ℤ) ∣ det x W) (hy : (Δ:ℤ) ∣ det x V) (i j : ℤ) :
    num Δ x (point W V i j) = i*num Δ x W+j*num Δ x V := by
  have h : det x (point W V i j) = (Δ:ℤ)*(i*num Δ x W+j*num Δ x V) := by
    rw [mul_add, mul_left_comm _ i,mul_left_comm (Δ:ℤ) j,mul_num hx,mul_num hy]
    simp only [det,point]
    ring
  rw [num,h,Int.mul_ediv_cancel_left _ (by positivity : (Δ:ℤ) ≠ 0)]

theorem first_point (hΔ : 0 < Δ) (hv : det W V = (Δ:ℤ)) (i j : ℤ) :
    num Δ (point W V i j) V = i := by
  have he : det (point W V i j) V = (Δ:ℤ)*i := by
    rw [← hv]
    simp only [det,point]
    ring
  rw [num,he,Int.mul_ediv_cancel_left _ (by positivity : (Δ:ℤ) ≠ 0)]

theorem second_point (hΔ : 0 < Δ) (hv : det W V = (Δ:ℤ)) (i j : ℤ) :
    num Δ W (point W V i j) = j := by
  have he : det W (point W V i j) = (Δ:ℤ)*j := by
    rw [← hv]
    simp only [det,point]
    ring
  rw [num,he,Int.mul_ediv_cancel_left _ (by positivity : (Δ:ℤ) ≠ 0)]

theorem reconstruct (hΔ : 0 < Δ) (hv : det W V = (Δ:ℤ))
    (h1 : (Δ:ℤ) ∣ det z V) (h2 : (Δ:ℤ) ∣ det W z) :
    point W V (num Δ z V) (num Δ W z) = z := by
  have aux (f : Vec → ℤ)
      (h : f (point W V (num Δ z V) (num Δ W z)) =
        num Δ z V*f W + num Δ W z*f V)
      (he : det z V*f W+det W z*f V = det W V*f z) :
      f (point W V (num Δ z V) (num Δ W z)) = f z := by
    apply mul_left_cancel₀ (show (Δ:ℤ) ≠ 0 by positivity)
    rw [h,mul_add,← mul_assoc,← mul_assoc,mul_num h1,mul_num h2,he,hv]
  exact Prod.ext (aux Prod.fst rfl (by unfold det; ring)) (aux Prod.snd rfl (by unfold det; ring))

theorem in_lattice (h : (Δ:ℤ) ∣ det x z) (w u : Vec) :
    (Δ:ℤ) ∣ det (point x w u.1 ((Δ:ℤ)*u.2)) z := by
  obtain ⟨n,hn⟩ := h
  use u.1*n+u.2*det w z
  simp only [det,point] at hn ⊢
  linear_combination u.1*hn

end BPSW.GramBasis

#check @BPSW.GramBasis.mul_num
#check @BPSW.GramBasis.neg_num
#check @BPSW.GramBasis.point_num
#check @BPSW.GramBasis.first_point
#check @BPSW.GramBasis.second_point
#check @BPSW.GramBasis.reconstruct
#check @BPSW.GramBasis.in_lattice
#print axioms BPSW.GramBasis.mul_num
#print axioms BPSW.GramBasis.neg_num
#print axioms BPSW.GramBasis.point_num
#print axioms BPSW.GramBasis.first_point
#print axioms BPSW.GramBasis.second_point
#print axioms BPSW.GramBasis.reconstruct
#print axioms BPSW.GramBasis.in_lattice
