import BPSW.MinorUniqueEdgeGeometry
import BPSW.MinorProjective
import Mathlib.Tactic.FieldSimp

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorDirection


open BPSW.MinorLine BPSW.MinorFrame BPSW.MinorCompanion

variable {z v w : Vec} {D p : ℕ} {t u : ℤ}

theorem multiple (hz : primitive z) (hv : det z v = (D:ℤ)*t) (hw : det z w = (D:ℤ)*u) :
    ∃ m : ℤ, det v w = (D:ℤ)*m := by
  obtain ⟨a,ha,_⟩ := exists_companion z hz
  refine ⟨det v a*u-det w a*t,?_⟩
  unfold det at *
  linear_combination (v.1*a.2-v.2*a.1)*hw - (w.1*a.2-w.2*a.1)*hv - (v.1*w.2-v.2*w.1)*ha

noncomputable def L (s r : ℝ) (x : Vec) := s*tau x r
variable {s r : ℝ}

theorem cross (hD : 0 < D) (hv : det z v = (D:ℤ)*t) (hw : det z w = (D:ℤ)*u)
    {m : ℤ} (hm : det v w = (D:ℤ)*m) (s r : ℝ) :
    L s r z*m = L s r v*u-L s r w*t := by
  have he (i : Vec → ℤ) (h : i z*det v w = i v*det z w-i w*det z v) :
      (i z:ℝ)*m = (i v:ℝ)*u-(i w:ℝ)*t := by
    have h' : i z*m = i v*u-i w*t := by
      apply mul_left_cancel₀ (by positivity : (D:ℤ) ≠ 0)
      rw [hm,hv,hw] at h
      linear_combination h
    exact_mod_cast h'
  have h1 := he Prod.fst (by simp only [det]; ring)
  have h2 := he Prod.snd (by simp only [det]; ring)
  simp only [L,tau]
  linear_combination s*h1+s*r*h2

theorem separation (hz : primitive z) (hv : det z v = (D:ℤ)*t) (hw : det z w = (D:ℤ)*u)
    (hp : p.Prime) (hn : ¬p ∣ D) (hd : (p:ℤ) ∣ det v w) (hne : det v w ≠ 0)
    (h1 : 1 < L s r z) (h2 : 1 < L s r v) (h3 : 1 < L s r w)
    (h4 : L s r v ≤ 2) (h5 : L s r w ≤ 2) :
    (p:ℝ) ≤ 4*|(t:ℝ)/L s r v-(u:ℝ)/L s r w| := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun hh => hn (hh.symm ▸ dvd_zero p))
  obtain ⟨m,hm⟩ := multiple hz hv hw
  have hmp : p ∣ m.natAbs := by
    rw [hm,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
    exact (hp.dvd_mul.mp hd).resolve_left hn
  have hm0 : m ≠ 0 := fun he => hne (by rw [hm,he,mul_zero])
  have hp' : (p:ℝ) ≤ |(m:ℝ)| := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hmp
    have hh : (p:ℤ) ≤ |m| := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)
    exact_mod_cast hh
  have h0 := zero_lt_one.trans h1
  have hv' := zero_lt_one.trans h2
  have hw' := zero_lt_one.trans h3
  have hh : L s r v * L s r w * ((t:ℝ)/L s r v-(u:ℝ)/L s r w) = -(L s r z*m) := by
    rw [cross hD hv hw hm]
    field_simp
    ring
  have he := congrArg abs hh
  rw [abs_mul,abs_of_pos (mul_pos hv' hw'),abs_neg,abs_mul,abs_of_pos h0] at he
  refine hp'.trans ((le_mul_of_one_le_left (abs_nonneg _) h1.le).trans ?_)
  rw [← he]
  have h4' : L s r v * L s r w ≤ 4 :=
    (mul_le_mul h4 h5 hw'.le (by norm_num)).trans_eq (by norm_num)
  exact mul_le_mul_of_nonneg_right h4' (abs_nonneg _)

end BPSW.MinorDirection

#check @BPSW.MinorDirection.multiple
#check @BPSW.MinorDirection.cross
#check @BPSW.MinorDirection.separation
#print axioms BPSW.MinorDirection.multiple
#print axioms BPSW.MinorDirection.cross
#print axioms BPSW.MinorDirection.separation
