import BPSW.MinorDirection

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorProbeDifference


open BPSW.MinorLine
variable {z v w : Vec} {p F : ℕ} {a b : ℤ}

theorem quotient (hp : p.Prime) (hf : ¬ p ∣ F) (hd : (p:ℤ) ∣ det v w)
    (hv : det z v = (F:ℤ)-p*a) (hw : det z w = (F:ℤ)-p*b) :
    ∃ u : Vec, det z u = b-a ∧ v.1-w.1 = (p:ℤ)*u.1 ∧ v.2-w.2 = (p:ℤ)*u.2 := by
  have step (f : Vec → ℤ) (h : f z * det v w = f v * det z w - f w * det z v) :
      (p:ℤ) ∣ f v - f w := by
    have h1 : (p:ℤ) ∣ (F:ℤ)*(f v-f w) := by
      obtain ⟨m,hm⟩ := hd
      rw [hm,hv,hw] at h
      refine ⟨f z*m + f v*b - f w*a,?_⟩
      linear_combination -h
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h1
    rw [Int.natCast_dvd]
    exact (hp.dvd_mul.mp h1).resolve_left hf
  obtain ⟨l,hl⟩ := step Prod.fst (by unfold det; ring)
  obtain ⟨r,hr⟩ := step Prod.snd (by unfold det; ring)
  refine ⟨(l,r),?_,hl,hr⟩
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  simp only [det] at hv hw ⊢
  linear_combination hv - hw - z.1*hr + z.2*hl

theorem witness {s k : ℤ} {j B : ℕ} {u c : ℤ} (he : u*k-s*c = 1)
    (hj : 0 < j) (hs : (j:ℤ) < dot s k z) (hB : B ≤ p) (hp : p.Prime) (hf : ¬ p ∣ F)
    (hd : (p:ℤ) ∣ det v w) (hv : det z v = (F:ℤ)-p*a) (hw : det z w = (F:ℤ)-p*b)
    (hsub : b-a = (j:ℤ)) (hsmall : |dot s k v-dot s k w| ≤ dot s k z) :
    Bad z s k j 1 B := by
  obtain ⟨q,hq,hx,hy⟩ := quotient hp hf hd hv hw
  rw [hsub] at hq
  refine ⟨dot s k q,?_,?_,?_,?_⟩
  · intro hn
    have hdvd : dot s k z ∣ (j:ℤ) := by
      refine ⟨-dot u c q,?_⟩
      unfold dot at *
      unfold det at hq
      linear_combination -hq + (z.1*q.2-z.2*q.1)*(-he) + (u*z.1+c*z.2)*hn
    exact hs.not_ge (Int.le_of_dvd (by exact_mod_cast hj) hdvd)
  · have hh : dot s k v-dot s k w = p*dot s k q := by
      unfold dot
      linear_combination s*hx+k*hy
    rw [hh,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hsmall
    rw [Nat.cast_one,one_mul]
    exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hB) (abs_nonneg _)).trans hsmall
  · use q.1
    rw [← hq]
    unfold det dot
    ring
  · use q.2
    rw [← hq]
    unfold det dot
    ring

end BPSW.MinorProbeDifference

#check @BPSW.MinorProbeDifference.quotient
#check @BPSW.MinorProbeDifference.witness
#print axioms BPSW.MinorProbeDifference.quotient
#print axioms BPSW.MinorProbeDifference.witness
