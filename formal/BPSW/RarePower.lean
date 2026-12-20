import BPSW.SignalPhase

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.RarePower


open BPSW.SignalPhase

variable {A : Finset ℕ} {Y X J : ℕ}

def address (f : Fin J → ↥A) := ∏ j, (f j).val
noncomputable def wt (w : ℕ → ℂ) (f : Fin J → ↥A) := ∏ j, w (f j).val
noncomputable def fiber (A : Finset ℕ) (J n : ℕ) :=
  Finset.univ.filter (fun f : Fin J → ↥A => address f = n)
noncomputable def coef (A : Finset ℕ) (J : ℕ) (w : ℕ → ℂ) (n : ℕ) :=
  ∑ f ∈ fiber A J n, wt w f

theorem phase (ha : ∀ a ∈ A, 0 < a) (hY : 0 < Y) (P : ℕ) (k : ℤ)
    (f : Fin J → ↥A) :
    (∏ j, rot P Y k (f j).val) = rot P (Y^J) k (address f) := by
  have he (E : Finset (Fin J)) :
      (∏ j ∈ E, rot P Y k (f j).val) = rot P (Y^E.card) k (∏ j ∈ E, (f j).val) := by
    induction E using Finset.induction_on with
    | empty => simp [rot,ArcNode.e]
    | @insert j E hj ih =>
      rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,pow_succ',
        Finset.prod_insert hj,ih,SignalPhase.mul hY (by positivity) (ha _ (f j).property)
          (Finset.prod_pos fun i _ => ha _ (f i).property)]
  simpa only [Finset.card_univ,Fintype.card_fin,address] using he Finset.univ

theorem maps (ha : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y) (hx : (2*Y)^J ≤ X)
    (f : Fin J → ↥A) (_ : f ∈ Finset.univ) : address f ∈ Finset.Icc 1 X := by
  refine Finset.mem_Icc.mpr ⟨Finset.prod_pos fun i _ => (ha _ (f i).property).1,?_⟩
  refine le_trans (Finset.prod_le_prod' (s := Finset.univ)
    (fun i _ => (ha _ (f i).property).2)) ?_
  simpa using hx

theorem expand (ha : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y) (hY : 0 < Y) (hx : (2*Y)^J ≤ X)
    (w : ℕ → ℂ) (P : ℕ) (k : ℤ) :
    (∑ a ∈ A, w a * rot P Y k a)^J =
      ∑ n ∈ Finset.Icc 1 X, coef A J w n * rot P (Y^J) k n := by
  have hs : (∑ a : ↥A, w a.val * rot P Y k a.val) =
      ∑ a ∈ A, w a * rot P Y k a := Finset.sum_attach A (fun a => w a * rot P Y k a)
  have he := Fintype.prod_sum (fun (_ : Fin J) (a : ↥A) => w a.val * rot P Y k a.val)
  simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_mul_distrib,phase (fun a h => (ha a h).1) hY] at he
  rw [he]
  change (∑ f : Fin J → ↥A, wt w f * rot P (Y^J) k (address f)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (maps ha hx)
    (fun f => wt w f * rot P (Y^J) k (address f))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coef,Finset.sum_mul]
  exact Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]

end BPSW.RarePower

#check @BPSW.RarePower.phase
#check @BPSW.RarePower.maps
#check @BPSW.RarePower.expand
#print axioms BPSW.RarePower.phase
#print axioms BPSW.RarePower.maps
#print axioms BPSW.RarePower.expand
