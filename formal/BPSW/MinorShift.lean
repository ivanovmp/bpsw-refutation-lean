import BPSW.MinorRepresentative
import BPSW.MinorLocalLine
import BPSW.MinorResidues

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorShift


open BPSW.MinorLine BPSW.MinorRepresentative BPSW.MinorFrame
variable {T : Finset ℕ} {z : ℕ → Vec} {u c s d : ℤ}

def allowed (T : Finset ℕ) (z : ℕ → Vec) (s d : ℤ) :=
  ∀ p ∈ T, ¬(p:ℤ) ∣ dot s d (z p)

theorem nonzero {p : ℕ} (hp : p.Prime) {v : Vec} (hv : primitive v) :
    (v.1:ZMod p) ≠ 0 ∨ (v.2:ZMod p) ≠ 0 := by
  by_contra! he
  have hd := Nat.dvd_gcd
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he.1))
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he.2))
  rw [show v.1.natAbs.gcd v.2.natAbs = 1 from hv] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

private theorem completion (p : ℕ) (h : u*d-s*c=1) :
    (u:ZMod p)*d-(s:ZMod p)*c = 1 := by
  exact_mod_cast congrArg (fun x : ℤ => (x:ZMod p)) h

private theorem at_prime {p : ℕ} {t : ℤ} (v : Vec) :
    (p:ℤ) ∣ dot (u+t*s) (c+t*d) v ↔
    ((u:ZMod p)+(t:ZMod p)*s)*v.1+((c:ZMod p)+(t:ZMod p)*d)*v.2 = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [dot,Int.cast_add,Int.cast_mul]

private theorem lower {p : ℕ} (v : Vec) :
    (¬(p:ℤ) ∣ dot s d v) ↔ (s:ZMod p)*v.1+(d:ZMod p)*v.2 ≠ 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [dot,Int.cast_add,Int.cast_mul,ne_eq]

theorem exists_iff (ht : ∀ p ∈ T, p.Prime) (hz : ∀ p ∈ T, primitive (z p))
    (h : u*d-s*c=1) :
    (∃ t : ℤ, lines T z (u+t*s) (c+t*d)) ↔ allowed T z s d := by
  constructor
  · rintro ⟨t,he⟩ p hp
    rw [lower]
    exact (MinorLocalLine.exists_iff (ht p hp) (nonzero (ht p hp) (hz p hp))
      (completion p h)).mp ⟨t,(at_prime _).mp (he p hp)⟩
  intro ha
  have sol (p : ↥T) := (MinorLocalLine.exists_iff (ht _ p.property)
    (nonzero (ht _ p.property) (hz _ p.property)) (completion p.val h)).mpr
    ((lower _).mp (ha _ p.property))
  obtain ⟨t,he⟩ := MinorResidues.surjective T ht (fun p => (sol p).choose)
  refine ⟨t,fun p hp => (at_prime _).mpr ?_⟩
  rw [show (t:ZMod p) = (sol ⟨p,hp⟩).choose from congrFun he ⟨p,hp⟩]
  exact (sol ⟨p,hp⟩).choose_spec

theorem period (ht : ∀ p ∈ T, p.Prime) (hz : ∀ p ∈ T, primitive (z p))
    (h : u*d-s*c=1) {r : ℤ} (hr : lines T z (u+r*s) (c+r*d)) (t : ℤ) :
    lines T z (u+t*s) (c+t*d) ↔ (↑(∏ p ∈ T,p):ℤ) ∣ t-r := by
  rw [MinorResidues.dvd_iff T ht]
  constructor
  · intro he p hp
    have hs := (exists_iff ht hz h).mp ⟨r,hr⟩
    have hu := (MinorLocalLine.exists_unique_iff (ht p hp) (nonzero (ht p hp) (hz p hp))
      (completion p h)).mpr ((lower _).mp (hs p hp))
    exact hu.unique ((at_prime _).mp (he p hp)) ((at_prime _).mp (hr p hp))
  intro he p hp
  rw [at_prime,he p hp]
  exact (at_prime _).mp (hr p hp)

end BPSW.MinorShift

#check @BPSW.MinorShift.nonzero
#check @BPSW.MinorShift.exists_iff
#check @BPSW.MinorShift.period
#print axioms BPSW.MinorShift.nonzero
#print axioms BPSW.MinorShift.exists_iff
#print axioms BPSW.MinorShift.period
