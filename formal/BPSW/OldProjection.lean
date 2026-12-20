import BPSW.OldPowerImage

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldProjection

open OldPowerImage
variable {A U R : Type*} [CommGroup A] [CommGroup U] [CommGroup R]

abbrev oldGroup (A : Type*) (K : Subgroup U) (E : ℕ) :=
  A × (U ⧸ (powerImage K E))

abbrev lateGroup (R : Type*) [CommGroup R] (E : ℕ) :=
  R ⧸ powerImage (⊤ : Subgroup R) E

def project (K : Subgroup U) (E : ℕ) :
    (A × U × R) →* oldGroup A K E × lateGroup R E where
  toFun x := ((x.1, QuotientGroup.mk' (powerImage K E) x.2.1),
    QuotientGroup.mk' (powerImage (⊤ : Subgroup R) E) x.2.2)
  map_one' := by simp
  map_mul' x y := by simp

theorem project_onto (K : Subgroup U) (E : ℕ) :
    Function.Surjective (project (A := A) (R := R) K E) := by
  rintro ⟨⟨a, y⟩, z⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (powerImage K E) y
  obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective (powerImage (⊤ : Subgroup R) E) z
  exact ⟨(a, u, r), rfl⟩

theorem late_pow (E : ℕ) (h : lateGroup R E) : h ^ E = 1 := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective (powerImage (⊤ : Subgroup R) E) h
  rw [← map_pow, quotient_powerImage_eq_one_iff]
  exact ⟨r, Subgroup.mem_top _, rfl⟩

/-- The actual product quotient satisfies the preimage condition in
OldPower. Only the paid and label coordinates constrain the root. -/
theorem project_root (K : Subgroup U) (E : ℕ) (x : A × U × R)
    (hx : project K E x = 1) :
    ∃ z ∈ {y : A × U × R | y.1 = 1 ∧ y.2.1 ∈ K}, z ^ E = x := by
  have ha : x.1 = 1 := congrArg (fun p : oldGroup A K E × lateGroup R E => p.1.1) hx
  have hu : QuotientGroup.mk' (powerImage K E) x.2.1 = 1 :=
    congrArg (fun p : oldGroup A K E × lateGroup R E => p.1.2) hx
  have hr : QuotientGroup.mk' (powerImage (⊤ : Subgroup R) E) x.2.2 = 1 :=
    congrArg (fun p : oldGroup A K E × lateGroup R E => p.2) hx
  obtain ⟨u, hK, heu⟩ := (quotient_powerImage_eq_one_iff _ _ _).mp hu
  obtain ⟨r, _, her⟩ := (quotient_powerImage_eq_one_iff _ _ _).mp hr
  refine ⟨(1, u, r), ⟨rfl, hK⟩, ?_⟩
  rw [Prod.pow_mk, Prod.pow_mk, one_pow, heu, her, ← ha]

end BPSW.OldProjection
#check @BPSW.OldProjection.project_onto
#print axioms BPSW.OldProjection.project_onto
#check @BPSW.OldProjection.late_pow
#print axioms BPSW.OldProjection.late_pow
#check @BPSW.OldProjection.project_root
#print axioms BPSW.OldProjection.project_root
