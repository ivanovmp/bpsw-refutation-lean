import BPSW.SieveSupply

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical

namespace BPSW.SieveCrt

abbrev U (m : ℕ) := (ZMod m)ˣ

variable {m n : ℕ} {V W : Type} [CommGroup V] [CommGroup W]

theorem reduce {a : ℕ} (h : m ∣ n) (x : U n) (hx : (x : ZMod n) = a) :
    (ZMod.unitsMap h x : ZMod m) = a := by
  rw [ZMod.unitsMap_val,hx,ZMod.cast_natCast h]

theorem combine [NeZero m] [NeZero n] (h : m.Coprime n) (x : U m) (y : U n) :
    ∃ z : U (m*n), ZMod.unitsMap (dvd_mul_right m n) z = x ∧
      ZMod.unitsMap (dvd_mul_left n m) z = y := by
  let a := Nat.chineseRemainder h (x : ZMod m).val (y : ZMod n).val
  have ha : ((a.val : ℕ) : ZMod m) = x :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr a.property.1).trans (ZMod.natCast_zmod_val _)
  have hb : ((a.val : ℕ) : ZMod n) = y :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr a.property.2).trans (ZMod.natCast_zmod_val _)
  have hm := (ZMod.isUnit_iff_coprime _ _).mp (ha.symm ▸ x.isUnit : IsUnit (a.val : ZMod m))
  have hn := (ZMod.isUnit_iff_coprime _ _).mp (hb.symm ▸ y.isUnit : IsUnit (a.val : ZMod n))
  let z := ZMod.unitOfCoprime a.val (hm.mul_right hn)
  have hz : (z : ZMod (m*n)) = a.val := ZMod.coe_unitOfCoprime _ _
  exact ⟨z,Units.ext ((reduce _ z hz).trans ha),Units.ext ((reduce _ z hz).trans hb)⟩

def join (f : U m →* V) (g : U n →* W) : U (m*n) →* V × W :=
  (f.comp (ZMod.unitsMap (dvd_mul_right m n))).prod
    (g.comp (ZMod.unitsMap (dvd_mul_left n m)))

theorem onto [NeZero m] [NeZero n] (h : m.Coprime n)
    {f : U m →* V} {g : U n →* W} (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (join f g) := by
  rintro ⟨v,w⟩
  obtain ⟨x,rfl⟩ := hf v
  obtain ⟨y,rfl⟩ := hg w
  obtain ⟨z,hx,hy⟩ := combine h x y
  exact ⟨z,Prod.ext (congrArg f hx) (congrArg g hy)⟩

/-- A single target class in a quotient of the actual unit group. -/
def Class (m j : ℕ) (F : ℕ → Prop) : Prop :=
  ∃ (V : Type) (_ : CommGroup V) (_ : Fintype V)
      (f : U m →* V) (x : V), Function.Surjective f ∧ Fintype.card V = j ∧
    ∀ a : ℕ, 1 < a → ∀ u : U m, (u : ZMod m) = a → (f u = x ↔ F a)

theorem product [NeZero m] [NeZero n] {F G : ℕ → Prop} {j k : ℕ}
    (h : m.Coprime n) (hf : Class m j F) (hg : Class n k G) :
    Class (m*n) (j*k) (fun a => F a ∧ G a) := by
  obtain ⟨V,hV,hv,f,x,hs,rfl,hx⟩ := hf
  obtain ⟨W,hW,hw,g,y,ht,rfl,hy⟩ := hg
  refine ⟨V × W, inferInstance, inferInstance, join f g, (x,y), onto h hs ht,
    Fintype.card_prod V W, ?_⟩
  intro a ha u hu
  rw [Prod.ext_iff]
  exact and_congr (hx a ha _ (reduce (dvd_mul_right m n) u hu))
    (hy a ha _ (reduce (dvd_mul_left n m) u hu))

theorem paid [NeZero m] (b : ℕ) (hb : b.Coprime m) :
    Class m (Nat.totient m) (fun a => a ≡ b [MOD m]) := by
  refine ⟨U m,inferInstance,inferInstance,MonoidHom.id _,ZMod.unitOfCoprime b hb,
    Function.surjective_id, ZMod.card_units_eq_totient m, ?_⟩
  intro a _ u hu
  change u = _ ↔ _
  rw [← Units.val_inj,hu,ZMod.coe_unitOfCoprime,ZMod.natCast_eq_natCast_iff]

end BPSW.SieveCrt

#check @BPSW.SieveCrt.reduce
#check @BPSW.SieveCrt.combine
#check @BPSW.SieveCrt.onto
#check @BPSW.SieveCrt.product
#check @BPSW.SieveCrt.paid
#print axioms BPSW.SieveCrt.reduce
#print axioms BPSW.SieveCrt.combine
#print axioms BPSW.SieveCrt.onto
#print axioms BPSW.SieveCrt.product
#print axioms BPSW.SieveCrt.paid
