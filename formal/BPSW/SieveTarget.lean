import BPSW.SieveCrt
import BPSW.SieveKernel

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SieveCoset BPSW.SieveKernel

namespace BPSW.SieveTarget

variable {Q r a A : ℕ}

noncomputable def center (x : U Q) (A : ℕ) := (-1 : U Q) / x^A

theorem meets_iff (H : Subgroup (U Q)) (x u : U Q) (hu : (u : ZMod Q) = a) :
    QuotientGroup.mk' H u = QuotientGroup.mk' H (center x A) ↔ meets a H x A := by
  have hc : center x A / u = (-1 : U Q) / (u * x^A) := by
    simp only [center,div_eq_mul_inv,mul_inv_rev,mul_assoc]
  rw [eq_comm,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem,hc,meets]
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    rw [← hu, ← Units.val_mul, ← mul_assoc, mul_div_cancel, Units.val_neg, Units.val_one, neg_add_cancel]
  · rintro ⟨y,hy,he⟩
    have hh : u * (x ^ A * y) = -1 := by
      apply Units.ext
      rw [Units.val_mul,hu]
      exact eq_neg_of_add_eq_zero_left he
    rw [← hh,← mul_assoc,mul_comm (u * x^A) y,mul_div_cancel_right]
    exact hy

theorem card {m : ℕ} [NeZero m] (H : Subgroup (U m)) :
    Fintype.card (U m ⧸ H) = H.index := by
  rw [← Nat.card_eq_fintype_card,Subgroup.index_eq_card]

theorem high [NeZero Q] (H : Subgroup (U Q)) (x : U Q) (A : ℕ) :
    Class Q H.index (fun a => meets a H x A) := by
  refine ⟨U Q ⧸ H,inferInstance,inferInstance,QuotientGroup.mk' H,
    QuotientGroup.mk' H (center x A),QuotientGroup.mk'_surjective H,card H,?_⟩
  exact fun _ _ u hu => meets_iff H x u hu

theorem square_iff (u : U (r^2)) (hu : (u : ZMod (r^2)) = a) :
    u = -1 ↔ r^2 ∣ a+1 := by
  rw [← Units.val_inj, hu, Units.val_neg, Units.val_one, ← add_eq_zero_iff_eq_neg,
    ← Nat.cast_one (R := ZMod (r^2)), ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

theorem lifted [NeZero Q] (hr : r.Prime) (hd : r ∣ Q)
    (H : Subgroup (U Q)) (x : U Q) (A : ℕ) :
    (∀ a : ℕ, 1 < a → a.Coprime (Q*r) → ¬(meets a H x A ∧ r^2 ∣ a+1)) ∨
    Class (Q*r) (joint hd H).index (fun a => meets a H x A ∧ r^2 ∣ a+1) := by
  letI : NeZero (Q*r) := ⟨mul_ne_zero (NeZero.ne Q) hr.ne_zero⟩
  by_cases hh : ∃ a : ℕ, 1 < a ∧ a.Coprime (Q*r) ∧ meets a H x A ∧ r^2 ∣ a+1
  · right
    obtain ⟨a,_,ha,hm,hl⟩ := hh
    let u := ZMod.unitOfCoprime a ha
    have hu : (u : ZMod (Q*r)) = a := ZMod.coe_unitOfCoprime _ _
    have h1 := (meets_iff (A := A) H x (SieveKernel.reduce Q r u)
      (SieveCrt.reduce (dvd_mul_right Q r) u hu)).mpr hm
    have h2 := (square_iff (reduceSquare hd u) (SieveCrt.reduce (square_dvd hd) u hu)).mpr hl
    let J := joint hd H
    refine ⟨U (Q*r) ⧸ J,inferInstance,inferInstance,QuotientGroup.mk' J,
      QuotientGroup.mk' J u,QuotientGroup.mk'_surjective J,card J,?_⟩
    intro b _ v hv
    rw [quotient_eq_iff hd H,h1,h2]
    exact and_congr (meets_iff H x _ (SieveCrt.reduce (dvd_mul_right Q r) v hv))
      (square_iff _ (SieveCrt.reduce (square_dvd hd) v hv))
  · exact Or.inl fun a h1 ha h => hh ⟨a,h1,ha,h⟩

end BPSW.SieveTarget

#check @BPSW.SieveTarget.meets_iff
#check @BPSW.SieveTarget.card
#check @BPSW.SieveTarget.high
#check @BPSW.SieveTarget.square_iff
#check @BPSW.SieveTarget.lifted
#print axioms BPSW.SieveTarget.meets_iff
#print axioms BPSW.SieveTarget.card
#print axioms BPSW.SieveTarget.high
#print axioms BPSW.SieveTarget.square_iff
#print axioms BPSW.SieveTarget.lifted
