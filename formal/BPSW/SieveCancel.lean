import BPSW.SieveExceptional

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask BPSW.SieveExceptional

namespace BPSW.SieveCancel

theorem transit {m n d : ℕ} (ha : m ∣ n) (hb : n ∣ d) (x : U d) :
    ZMod.unitsMap ha (ZMod.unitsMap hb x) = ZMod.unitsMap (ha.trans hb) x := by
  rw [← MonoidHom.comp_apply,ZMod.unitsMap_comp]

theorem single {P q : ℕ} [Fact P.Prime] [NeZero q] (hp : 17 ≤ P) (hc : P.Coprime q)
    (χ : DirichletCharacter ℂ (P*q)) (hi : χ.IsPrimitive) (hχ : χ^2 = 1) :
    ∃ C : Finset (U P), 1 ∉ C ∧ -1 ∉ C ∧ (3/4:ℝ) * Nat.totient P ≤ C.card ∧
      Cancel C (fun i => i = ⟨P*q,χ⟩) := by
  obtain ⟨ψ,hne,he,hu⟩ := component (Fact.out : P.Prime) hc χ hi hχ
  obtain ⟨u,_,_,_,_,_,hs,_,hsize⟩ := SieveBalance.exists_balanced hp ψ hne he
  refine ⟨(SieveBalance.forbidden u)ᶜ,by simp [SieveBalance.forbidden],
    by simp [SieveBalance.forbidden],?_,?_⟩
  · simpa only [U,ZMod.card_units_eq_totient] using hsize
  rintro m _ i rfl hd f hf hg
  change P*q ∣ P*m at hd
  have hd' : q ∣ m := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos P) hd
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) hs
  have h1 : ZMod.unitsMap (dvd_mul_left q P) (ZMod.unitsMap hd (f y)) = 1 := by
    rw [transit]
    have h2 := congrArg (ZMod.unitsMap hd') (hg y)
    rw [transit,map_one] at h2
    exact h2
  change χ (ZMod.unitsMap hd (f y)) = ψ y
  rw [hu _ h1,transit,hf,inv_inv]

end BPSW.SieveCancel

#check @BPSW.SieveCancel.transit
#check @BPSW.SieveCancel.single
#print axioms BPSW.SieveCancel.transit
#print axioms BPSW.SieveCancel.single
