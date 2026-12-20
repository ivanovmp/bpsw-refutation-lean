import BPSW.ArcGrid
import BPSW.ArcFourier

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcSmooth


open BPSW.ArcGrid BPSW.ArcNode
variable {M m : ℕ} [NeZero M] {P : ℝ}

noncomputable def pt (P : ℝ) (j : ZMod M) : ℝ := P * ((j.val:ℝ) / M - 1/2)
noncomputable def L (m : ℕ) (P z : ℝ) (j : ZMod M) : ℝ :=
  ArcFejer.L m ((z - pt P j) / P)
noncomputable def prob (m : ℕ) (P z : ℝ) (j : ZMod M) := L m P z j / (M:ℝ)
noncomputable def slope (m : ℕ) (k : ℤ) := ((m:ℝ)-|(k:ℝ)|)/(m:ℝ)
noncomputable def amp (m : ℕ) (P z : ℝ) (k : ℤ) :=
  (slope m k:ℂ) * e ((z/P + 1/2)*(k:ℝ))

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e,Complex.norm_exp]
  simp

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem wave_eq (k : ℤ) (j : ZMod M) :
    wave k j = e (-(j.val:ℝ)/M * k) := by
  have he : j * -(k:ZMod M) = (↑(↑j.val:ℤ):ZMod M) * (↑(-k):ZMod M) := by
    simp
  rw [wave,he,ArcWave.eq_exp,e]
  congr 1
  push_cast
  ring

theorem expand (m : ℕ) (hP : 0 < P) (z : ℝ) (j : ZMod M) :
    (L m P z j : ℂ) = poly m (amp m P z) j := by
  rw [L,ArcFourier.expand,poly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [amp,wave_eq,mul_assoc,← e_add]
  unfold slope
  congr 2
  unfold pt
  field_simp
  ring

theorem mass (hm : 0 < m) (h : 2*m < M) (hP : 0 < P) (z : ℝ) :
    (∑ j : ZMod M, prob m P z j) = 1 := by
  apply Complex.ofReal_injective
  simp only [prob,← Finset.sum_div,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,expand m hP z,Complex.ofReal_one]
  rw [average h]
  simp [amp,slope,e,hm.ne']

end BPSW.ArcSmooth

#check @BPSW.ArcSmooth.norm_e
#check @BPSW.ArcSmooth.e_add
#check @BPSW.ArcSmooth.wave_eq
#check @BPSW.ArcSmooth.expand
#check @BPSW.ArcSmooth.mass
#print axioms BPSW.ArcSmooth.norm_e
#print axioms BPSW.ArcSmooth.e_add
#print axioms BPSW.ArcSmooth.wave_eq
#print axioms BPSW.ArcSmooth.expand
#print axioms BPSW.ArcSmooth.mass
