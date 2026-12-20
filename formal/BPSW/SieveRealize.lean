import BPSW.SieveMask

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SieveFourier BPSW.SievePrimitive BPSW.SieveProject BPSW.SieveMask

namespace BPSW.SieveRealize

variable {P m j : ℕ} [NeZero P] [NeZero m] {T : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ} {F : ℕ → Prop}

theorem project (hc : P.Coprime m) (hz : Cancel C except)
    (ht : ∀ a ∈ T, w a ≠ 0 → 1 < a ∧ a.Coprime (P*m))
    (hf : Class m j F) {δ : ℝ} (hd : (Nat.totient P : ℝ) * j * δ = C.card)
    (v : ℕ → ℝ)
    (hv : ∀ a ∈ T, v a = if F a then masked C w a else 0) :
    Projects T w (P*m) C.card except δ (∑ a ∈ T, v a) := by
  obtain ⟨V,hV,hvV,g,x,hs,rfl,hx⟩ := hf
  let π := join (MonoidHom.id (U P)) g
  let y (a : ℕ) := if h : a.Coprime (P*m) then ZMod.unitOfCoprime a h else (1 : U (P*m))
  have hy (a : ℕ) (h : a.Coprime (P*m)) : (y a : ZMod (P*m)) = a := by
    unfold y
    rw [dif_pos h,ZMod.coe_unitOfCoprime]
  refine ⟨U P × V,inferInstance,inferInstance,π,fun a => π (y a),C ×ˢ {x},
    onto hc Function.surjective_id hs,?_,killed C x g hc hz,?_,?_,?_⟩
  · exact fun a ha ho => ⟨y a,hy a (ht a ha ho).2,rfl⟩
  · simp
  · simpa only [Finset.card_product, Finset.card_singleton,mul_one,Fintype.card_prod,
      Nat.cast_mul, U,ZMod.card_units_eq_totient] using hd
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hv a ha,masked]
  by_cases hw : w a = 0
  · simp [hw]
  obtain ⟨hl,hu⟩ := ht a ha hw
  have he : π (y a) ∈ C ×ˢ ({x} : Finset V) ↔ accept C a ∧ F a := by
    rw [Finset.mem_product, Finset.mem_singleton]
    exact and_congr (unit_iff C _ (reduce (dvd_mul_right P m) _ (hy a hu)))
      (hx a hl _ (reduce (dvd_mul_left m P) _ (hy a hu)))
  simp only [he]
  by_cases h : F a <;> simp [h]

end BPSW.SieveRealize

#check @BPSW.SieveRealize.project
#print axioms BPSW.SieveRealize.project
