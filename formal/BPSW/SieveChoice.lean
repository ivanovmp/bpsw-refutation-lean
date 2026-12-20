import BPSW.SieveLargePrime

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped Classical
open DirichletCharacter BPSW.SievePage BPSW.SieveLandau BPSW.SieveLargePrime

namespace BPSW.SieveChoice

def Mode (D W R P T : ℕ) (except : Family → Prop) : Prop :=
  (T = W ∧ P = 1 ∧ except = fun _ => False) ∨
    (T = R ∧ P.Prime ∧ D < P ∧ P ≤ W ∧ ∃ q : ℕ, ∃ χ : DirichletCharacter ℂ (P*q),
      0 < q ∧ P.Coprime q ∧ χ.IsPrimitive ∧ χ^2 = 1 ∧
        except = fun i => i = ⟨P*q,χ⟩)

structure Plan (D W R P T : ℕ) (except : Family → Prop) : Prop where
  mode : Mode D W R P T except
  small : Small (scale R)
  upper : T ≤ R
  good : ∀ i : Family, i.1 ≤ T → ¬except i → ¬Exceptional R (scale R) i

theorem choose (D : ℕ) : ∃ B : ℕ, ∀ R : ℕ, B ≤ R → ∀ W : ℕ, W ≤ R →
    ∃ P T : ℕ, ∃ except : Family → Prop, Plan D W R P T except := by
  obtain ⟨B,hB⟩ := eventual D
  refine ⟨B,fun R hr W hw => ?_⟩
  obtain ⟨hs,h1,hp⟩ := hB R hr
  by_cases hh : ∃ i : Family, i.1 ≤ W ∧ Exceptional R (scale R) i
  · obtain ⟨i,hi,he⟩ := hh
    obtain ⟨p,q,χ,hpr,hD,hq,hc,hχ,h2,rfl⟩ := hp i he
    have hu : p ≤ W := (Nat.le_mul_of_pos_right p hq).trans hi
    refine ⟨p,R,(fun j => j = ⟨p*q,χ⟩),.inr ⟨rfl,hpr,hD,hu,q,χ,hq,hc,hχ,h2,rfl⟩,
      hs,le_rfl,?_⟩
    exact fun j _ hn hj => hn (h1.unique _ _ hj he)
  · refine ⟨1,W,(fun _ => False),.inl ⟨rfl,rfl,rfl⟩,hs,hw,?_⟩
    exact fun j hj _ he => hh ⟨j,hj,he⟩

end BPSW.SieveChoice

#check @BPSW.SieveChoice.choose
#print axioms BPSW.SieveChoice.choose
