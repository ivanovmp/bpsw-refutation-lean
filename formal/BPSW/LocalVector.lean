import BPSW.OrderVector
import BPSW.NegFifteenSupport
import Mathlib.RingTheory.IntegralDomain

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.LocalPrescription BPSW.NegFifteenSupport

namespace BPSW.LocalVector

theorem cyclic (U : Type) [CommGroup U] [Fintype U] [IsCyclic U] :
    IsCyclic (AddChar (Additive U) ℂ) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := U)
  let eval : AddChar (Additive U) ℂ →* ℂ :=
    { toFun := fun χ => χ (Additive.ofMul g)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  apply isCyclic_of_injective_ringHom eval
  intro χ ψ h
  apply DFunLike.ext
  intro u
  let f : U →* ℂ := χ.toMonoidHom
  let d : U →* ℂ := ψ.toMonoidHom
  change f u.toMul = d u.toMul
  obtain ⟨n,hn⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg u.toMul)
  change g ^ n = u.toMul at hn
  rw [← hn, map_pow, map_pow]
  exact congrArg (fun z : ℂ => z ^ n) h

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] {Q : ℕ}

theorem injective (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) :
    Function.Injective (fun ν : NegFifteenClass.Char Q => fun i => localChar ρ i ν) := by
  intro ν μ he
  apply DFunLike.ext
  intro u
  let f : (ZMod Q)ˣ →* ℂ := ν.toMonoidHom
  let d : (ZMod Q)ˣ →* ℂ := μ.toMonoidHom
  change f u.toMul = d u.toMul
  obtain ⟨x,hx⟩ := ρ.surjective u.toMul
  rw [← hx, ← Finset.univ_prod_mulSingle x, map_prod, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact DFunLike.congr_fun (congrFun he i) (Additive.ofMul (x i))

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)]

/-- Direct bound for the mass appearing in MasterDeletion.Sample. -/
theorem count (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (S : Finset (NegFifteenClass.Char Q)) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ ν ∈ S, (mass ρ ν : ℝ) ≤ L) :
    (S.card : ℝ) ≤ L ^ 3 * 2 ^ Fintype.card ι := by
  let f (ν : NegFifteenClass.Char Q) := fun i => localChar ρ i ν
  letI : ∀ i, IsCyclic (AddChar (Additive (G i)) ℂ) := fun i => cyclic (G i)
  rw [← Finset.card_image_of_injective S (show Function.Injective f from injective ρ)]
  apply OrderVector.count _ hL
  intro z hz
  obtain ⟨ν,hν,rfl⟩ := Finset.mem_image.mp hz
  exact hs ν hν

end BPSW.LocalVector

#check @BPSW.LocalVector.cyclic
#check @BPSW.LocalVector.injective
#check @BPSW.LocalVector.count
#print axioms BPSW.LocalVector.cyclic
#print axioms BPSW.LocalVector.injective
#print axioms BPSW.LocalVector.count
