import BPSW.SieveCrt

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SieveFourier BPSW.SievePrimitive BPSW.SieveProject

namespace BPSW.SieveMask

variable {P m j : ℕ} {V : Type} [CommGroup V]

def accept (C : Finset (U P)) (a : ℕ) := ∃ x ∈ C, (x : ZMod P) = a

noncomputable def masked (C : Finset (U P)) (w : ℕ → ℝ) (a : ℕ) :=
  if accept C a then w a else 0

def Cancel (C : Finset (U P)) (except : Packet → Prop) : Prop :=
  ∀ (m : ℕ), P.Coprime m → ∀ i : Packet, except i → ∀ hd : i.1 ∣ P*m,
  ∀ f : U P → U (P*m),
    (∀ x, ZMod.unitsMap (dvd_mul_right P m) (f x) = x⁻¹) →
    (∀ x, ZMod.unitsMap (dvd_mul_left m P) (f x) = 1) →
    (∑ x ∈ C, i.2 (ZMod.unitsMap hd (f x))) = 0

theorem unit_iff (C : Finset (U P)) (x : U P) {a : ℕ} (hx : (x : ZMod P) = a) :
    x ∈ C ↔ accept C a := by
  refine ⟨fun h => ⟨x,h,hx⟩,?_⟩
  rintro ⟨y,hy,he⟩
  exact (show y = x from Units.ext (he.trans hx.symm)) ▸ hy

theorem killed [NeZero P] [NeZero m] (C : Finset (U P)) (x : V)
    (g : U m →* V) (hc : P.Coprime m) {except : Packet → Prop} (hz : Cancel C except)
    (χ : Dual (U P × V))
    (h : except (key (join (MonoidHom.id (U P)) g) χ)) :
    target (C ×ˢ ({x} : Finset V)) χ = 0 := by
  let π := join (MonoidHom.id (U P)) g
  let i := key π χ
  choose f hf hg using fun y : U P => combine hc y⁻¹ 1
  have hd : i.1 ∣ P*m := (lift π χ).conductor_dvd_level
  have hh := hz m hc i h hd f hf hg
  have he (y : U P) : i.2 (ZMod.unitsMap hd (f y)) =
      χ (Additive.ofMul (y⁻¹, (1:V))) := by
    have hu : π (f y) = (y⁻¹, (1:V)) := Prod.ext (hf y) ((congrArg g (hg y)).trans (map_one g))
    rw [← hu,← unit]
    have hl : DirichletCharacter.changeLevel hd i.2 = lift π χ :=
      (lift π χ).changeLevel_primitiveCharacter
    exact (by rw [← hl]; simp [DirichletCharacter.changeLevel_def])
  simp_rw [he] at hh
  rw [target,Finset.sum_product]
  simp only [Finset.sum_singleton]
  let b := χ (Additive.ofMul ((1:U P),x⁻¹))
  refine Eq.trans ?_ (show (∑ y ∈ C, χ (Additive.ofMul (y⁻¹,(1:V)))) * b = 0 by rw [hh,zero_mul])
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold b
  rw [← AddChar.map_add_eq_mul]
  change χ (Additive.ofMul (y,x)⁻¹) = χ (Additive.ofMul ((y⁻¹,(1:V)) * (1,x⁻¹)))
  simp

end BPSW.SieveMask

#check @BPSW.SieveMask.unit_iff
#check @BPSW.SieveMask.killed
#print axioms BPSW.SieveMask.unit_iff
#print axioms BPSW.SieveMask.killed
