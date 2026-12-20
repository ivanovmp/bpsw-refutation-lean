import BPSW.MasterCrt

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterRelay

open MasterCrt LocalPrescription
variable {S T P : Finset ℕ}

private noncomputable def cut (S T : Finset ℕ) : Factors S →* Factors T where
  toFun x q := if h : q.val ∈ S then x ⟨q.val, h⟩ else 1
  map_one' := by funext q; simp
  map_mul' x y := by funext q; simp only [Pi.mul_apply]; split <;> simp

/-- Keep exactly the common primes and insert 1 on missing factors. -/
noncomputable def relay (hS : Primes S) (hT : Primes T) :
    (ZMod (modulus S))ˣ →* (ZMod (modulus T))ˣ :=
  (split hT).symm.toMonoidHom.comp ((cut S T).comp (split hS).toMonoidHom)

theorem relay_apply (hS : Primes S) (hT : Primes T)
    (x : (ZMod (modulus S))ˣ) (q : ↥T) :
    split hT (relay hS hT x) q =
      if h : q.val ∈ S then split hS x ⟨q.val, h⟩ else 1 := by
  simp [relay, cut]

theorem relay_axis (hS : Primes S) (hT : Primes T) (p : ↥T) (hp : p.val ∈ S) :
    (relay hS hT).comp (includeAt hS p.val) = axis (split hT).symm p := by
  apply MonoidHom.ext
  intro x
  apply (split hT).injective
  funext q
  rw [MonoidHom.comp_apply, relay_apply]
  by_cases he : q = p
  · subst q
    rw [dif_pos hp, same hS ⟨p.val, hp⟩ x]
    simp [axis]
  · have hn : q.val ≠ p.val := fun h => he (Subtype.ext h)
    split
    · rw [other hS _ x _ hn]
      simp [axis, he]
    · simp [axis, he]

theorem relay_off (hS : Primes S) (hT : Primes T) (p : ℕ) (hp : p ∉ S ∩ T) :
    (relay hS hT).comp (includeAt hS p) = 1 := by
  apply MonoidHom.ext
  intro x
  apply (split hT).injective
  funext q
  rw [MonoidHom.comp_apply, relay_apply]
  split
  · next hq =>
      have hn : q.val ≠ p := fun h => hp (h ▸ Finset.mem_inter.mpr ⟨hq, q.property⟩)
      rw [other hS _ x _ hn]
      simp
  · simp

theorem point (hS : Primes S) (hP : Primes P) (hT : Primes T)
    (hd : Disjoint S P) (hsub : T ⊆ S ∪ P)
    (x : (ZMod (modulus S))ˣ) (y : (ZMod (modulus P))ˣ) (z : (ZMod (modulus T))ˣ)
    (n : ℕ) (hx : (x : ZMod (modulus S)) = n) (hy : (y : ZMod (modulus P)) = n)
    (hz : (z : ZMod (modulus T)) = n) :
    z = relay hS hT x * relay hP hT y := by
  apply (split hT).injective
  funext q
  rw [map_mul, Pi.mul_apply, relay_apply, relay_apply]
  rcases Finset.mem_union.mp (hsub q.property) with hs | hp
  · rw [dif_pos hs, dif_neg (Finset.disjoint_left.mp hd hs), mul_one]
    exact Units.ext ((split_nat hT z n hz q).trans (split_nat hS x n hx ⟨q.val, hs⟩).symm)
  · rw [dif_neg (Finset.disjoint_right.mp hd hp), dif_pos hp, one_mul]
    exact Units.ext ((split_nat hT z n hz q).trans (split_nat hP y n hy ⟨q.val, hp⟩).symm)

end BPSW.MasterRelay
#check @BPSW.MasterRelay.relay_apply
#print axioms BPSW.MasterRelay.relay_apply
#check @BPSW.MasterRelay.relay_axis
#print axioms BPSW.MasterRelay.relay_axis
#check @BPSW.MasterRelay.relay_off
#print axioms BPSW.MasterRelay.relay_off
#check @BPSW.MasterRelay.point
#print axioms BPSW.MasterRelay.point
