import BPSW.MinorCell

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorDet


open BPSW.MinorCell BPSW.ArcGate
variable {a b u v r s W : ℕ}

theorem small (hu : Rough W u) (ha : 0 < a) (ha' : a ≤ W) : u.Coprime a :=
  hu a (fun _ _ hd => (Nat.le_of_dvd ha hd).trans ha')

theorem nonzero (ha : 1 < a) (ha' : a ≤ W) (hc : a.Coprime b)
    (hu : Rough W u) (hv : Rough W v) (r s : ℕ) : t a b (u*v) (r*s) ≠ 0 := by
  intro he
  have h : b * (u*v) = a * (r*s) := by
    unfold t at he
    exact_mod_cast sub_eq_zero.mp he
  have hh := hc.dvd_of_dvd_mul_left (show a ∣ b*(u*v) by rw [h]; exact dvd_mul_right _ _)
  have hg := Nat.coprime_mul_iff_left.mpr
    ⟨small hu (by omega : 0 < a) ha',small hv (by omega : 0 < a) ha'⟩
  have h1 : (u*v).gcd a = 1 := hg
  rw [Nat.gcd_eq_right hh] at h1
  omega

theorem coprime (hv : Rough W v) (ht : t a b (u*v) (r*s) ≠ 0)
    (ht' : |t a b (u*v) (r*s)| ≤ (W:ℤ)) : v.Coprime s := by
  let z := t a b (u*v) (r*s)
  have hz : z.natAbs ≤ W := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact ht'
  have h := small hv (Int.natAbs_pos.mpr ht) hz
  have hd : v.gcd s ∣ z.natAbs := by
    apply Int.natCast_dvd.mp
    unfold z t
    apply dvd_sub
    · exact dvd_mul_of_dvd_right (by exact_mod_cast
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left v s) u)) _
    · exact dvd_mul_of_dvd_right (by exact_mod_cast
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right v s) r)) _
  have h1 := Nat.dvd_gcd (Nat.gcd_dvd_left v s) hd
  rw [show v.gcd z.natAbs = 1 from h] at h1
  exact Nat.eq_one_of_dvd_one h1

theorem cancel {u' r' : ℕ} (hc : (a*s).Coprime (b*v))
    (he : t a b (u*v) (r*s) = t a b (u'*v) (r'*s)) :
    u ≡ u' [MOD a*s] := by
  refine Nat.ModEq.cancel_left_of_coprime hc ?_
  apply Nat.modEq_iff_dvd.mpr
  use (r':ℤ) - r
  unfold t at he
  push_cast at he ⊢
  linear_combination -he

theorem recover {L u' r' : ℕ} (ha : 0 < a) (hs : 0 < s)
    (hu : L < u) (hu' : L < u') (hc : (a*s).Coprime (b*v))
    (he : t a b (u*v) (r*s) = t a b (u'*v) (r'*s))
    (hd : (u-(L+1))/(a*s) = (u'-(L+1))/(a*s)) : u = u' ∧ r = r' := by
  have h := cancel hc he
  have hm : u-(L+1) ≡ u'-(L+1) [MOD a*s] := by
    rw [Nat.modEq_iff_dvd,Nat.cast_sub hu,Nat.cast_sub hu']
    ring_nf
    have hh := Nat.modEq_iff_dvd.mp h
    ring_nf at hh
    exact hh
  have heq : u-(L+1) = u'-(L+1) := by
    have ht := Nat.mod_add_div (u-(L+1)) (a*s)
    rw [hd,show (u-(L+1))%(a*s) = (u'-(L+1))%(a*s) from hm,Nat.mod_add_div] at ht
    exact ht.symm
  have h0 : u = u' := by omega
  subst u'
  unfold t at he
  have hr : a*(r*s) = a*(r'*s) := by exact_mod_cast sub_right_inj.mp he
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hs (Nat.eq_of_mul_eq_mul_left ha hr)⟩

end BPSW.MinorDet

#check @BPSW.MinorDet.small
#check @BPSW.MinorDet.nonzero
#check @BPSW.MinorDet.coprime
#check @BPSW.MinorDet.cancel
#check @BPSW.MinorDet.recover
#print axioms BPSW.MinorDet.small
#print axioms BPSW.MinorDet.nonzero
#print axioms BPSW.MinorDet.coprime
#print axioms BPSW.MinorDet.cancel
#print axioms BPSW.MinorDet.recover
