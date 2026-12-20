import BPSW.MinorRowMean

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorRowLaw


open BPSW.MinorLine BPSW.MinorShift BPSW.MinorRowMean
variable {T : Finset ℕ} {z : ℕ → Vec} {e s d : ℕ}

theorem pos (ht : ∀ p ∈ T, p.Prime) : 0 < modN T :=
  Finset.prod_pos fun p hp => (ht p hp).pos

private theorem equal {r k : ℕ}
    (hs : ∀ p ∈ T, (s:ZMod p) = r) (hd : ∀ p ∈ T, (d:ZMod p) = k) :
    row T z s d = row T z r k := by
  have h : allowed T z s d ↔ allowed T z r k := by
    unfold allowed
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,dot,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,hs p hp,hd p hp]
  simp only [row,h]

private theorem per (T : Finset ℕ) (s : ℕ) (p : ℕ) (hp : p ∈ T) :
    ((s+modN T:ℕ):ZMod p) = s := by
  rw [modN,Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr
    (Finset.dvd_prod_of_mem (fun x => x) hp : p ∣ modN T),add_zero]

theorem left (T : Finset ℕ) (z : ℕ → Vec) (s d : ℕ) :
    row T z (s+modN T) d = row T z s d :=
  equal (per T s) (fun _ _ => rfl)

theorem right (T : Finset ℕ) (z : ℕ → Vec) (s d : ℕ) :
    row T z s (d+modN T) = row T z s d :=
  equal (fun _ _ => rfl) (per T d)

theorem scale (ht : ∀ p ∈ T, p.Prime) (he : ∀ p ∈ T, ¬p ∣ e)
    (z : ℕ → Vec) (s d : ℕ) : row T z (e*s) (e*d) = row T z s d := by
  have h : allowed T z ↑(e*s) ↑(e*d) ↔ allowed T z s d := by
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    have hh : dot ↑(e*s) ↑(e*d) (z p) = (e:ℤ)*dot s d (z p) := by
      unfold dot
      push_cast
      ring
    rw [hh,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,(ht p hp).dvd_mul,
      or_iff_right (he p hp),Int.natCast_dvd]
  simp only [row,h]

theorem zero {p : ℕ} (hp : p ∈ T) (hs : p ∣ s) (hd : p ∣ d) (z : ℕ → Vec) :
    row T z s d = 0 := by
  refine if_neg fun h => h p hp ?_
  exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hs) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)

end BPSW.MinorRowLaw

#check @BPSW.MinorRowLaw.pos
#check @BPSW.MinorRowLaw.left
#check @BPSW.MinorRowLaw.right
#check @BPSW.MinorRowLaw.scale
#check @BPSW.MinorRowLaw.zero
#print axioms BPSW.MinorRowLaw.pos
#print axioms BPSW.MinorRowLaw.left
#print axioms BPSW.MinorRowLaw.right
#print axioms BPSW.MinorRowLaw.scale
#print axioms BPSW.MinorRowLaw.zero
