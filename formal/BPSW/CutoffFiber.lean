import BPSW.SieveCrt

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.SieveCrt

namespace BPSW.CutoffFiber

abbrev Grid (D L : ℕ) := Fin D → U L

variable {D L Q m : ℕ}

theorem reduce_trans {a b c : ℕ} (h : a ∣ b) (k : b ∣ c) (x : U c) :
    ZMod.unitsMap h (ZMod.unitsMap k x) = ZMod.unitsMap (h.trans k) x :=
  DFunLike.congr_fun (ZMod.unitsMap_comp h k) _

theorem lift [NeZero L] (hQ : Q ∣ L) (hm : m ∣ L) (hc : Q.Coprime m)
    (u : U m) : ∃ t : U L, ZMod.unitsMap hQ t = 1 ∧ ZMod.unitsMap hm t = u := by
  haveI : NeZero Q := ⟨(Nat.pos_of_dvd_of_pos hQ (NeZero.pos L)).ne'⟩
  haveI : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hm (NeZero.pos L)).ne'⟩
  obtain ⟨z,hz,hu⟩ := combine hc 1 u
  have hk := hc.mul_dvd_of_dvd_of_dvd hQ hm
  obtain ⟨t,rfl⟩ := ZMod.unitsMap_surjective hk z
  rw [reduce_trans] at hz hu
  exact ⟨t,hz,hu⟩

def res (x : U L) := (x : ZMod L).val - 1

theorem iff_one [NeZero L] (hl : 1 < L) (hm : m ∣ L) (x : U L) :
    m ∣ res x ↔ ZMod.unitsMap hm x = 1 := by
  haveI : Fact (1 < L) := ⟨hl⟩
  have h : 1 ≤ (x : ZMod L).val :=
    Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (Units.ne_zero x))
  rw [res,← Nat.modEq_iff_dvd' h,← ZMod.natCast_eq_natCast_iff,Nat.cast_one,
    ZMod.natCast_val,← ZMod.unitsMap_val hm x,← Units.val_inj,Units.val_one,eq_comm]

def Local (Q : ℕ) (S : Finset (Grid D L)) (i : Fin D) : Prop :=
  ∀ x ∈ S, ∀ y : Grid D L, (∀ j, j ≠ i → y j = x j) →
    (∀ m, m ∣ Q → (m ∣ res (x i) ↔ m ∣ res (y i))) → y ∈ S

def Stable (Q : ℕ) (S : Finset (Grid D L)) : Prop := ∀ i, Local Q S i

variable {S : Finset (Grid D L)} {i : Fin D}

theorem Local.weaken {R : ℕ} (s : Local Q S i) (h : Q ∣ R) : Local R S i :=
  fun x hx y hy he => s x hx y hy fun m hm => he m (hm.trans h)

private theorem fiber_le [NeZero L] (hl : 1 < L) (hQ : Q ∣ L) (hm : m ∣ L)
    (hc : Q.Coprime m) (hs : Local Q S i) (a b : U m) :
    (S.filter fun x => ZMod.unitsMap hm (x i) = a).card ≤
    (S.filter fun x => ZMod.unitsMap hm (x i) = b).card := by
  obtain ⟨t,hq,ht⟩ := lift hQ hm hc (b * a⁻¹)
  let f (x : Grid D L) := Function.update x i (t * x i)
  have he (x : Grid D L) : f x i = t * x i := Function.update_self ..
  have hn (x : Grid D L) (j) (hj : j ≠ i) : f x j = x j := Function.update_of_ne hj ..
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hs x hx _ (hn x) ?_,?_⟩
    · intro d hd
      rw [iff_one hl (hd.trans hQ),iff_one hl (hd.trans hQ),he,map_mul,
        ← reduce_trans hd hQ t,hq,map_one,one_mul]
    rw [he,map_mul,ht,ha,inv_mul_cancel_right]
  intro x _ y _ h
  funext j
  have e := congrFun h j
  by_cases hj : j = i
  · subst j
    rw [he,he] at e
    exact mul_left_cancel e
  rw [hn _ _ hj,hn _ _ hj] at e
  exact e

theorem ratio [NeZero L] (hl : 1 < L) (hQ : Q ∣ L) (hm : m ∣ L)
    (hc : Q.Coprime m) (hs : Local Q S i) :
    ((S.filter fun x => m ∣ res (x i)).card:ℝ) = S.card / (m.totient:ℝ) := by
  haveI : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hm (NeZero.pos L)).ne'⟩
  have hf (x) (_ : x ∈ S) : ZMod.unitsMap hm (x i) ∈ Finset.univ := Finset.mem_univ _
  have hn : S.card = m.totient * (S.filter fun x => m ∣ res (x i)).card := by
    conv_lhs => rw [Finset.card_eq_sum_card_fiberwise hf]
    have he (b : U m) :
        (S.filter fun x => ZMod.unitsMap hm (x i) = b).card =
        (S.filter fun x => m ∣ res (x i)).card := by
      simp_rw [iff_one hl hm]
      exact le_antisymm (fiber_le hl hQ hm hc hs b 1) (fiber_le hl hQ hm hc hs 1 b)
    simp_rw [he]
    rw [Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,smul_eq_mul]
  have hp := Nat.totient_pos.mpr (NeZero.pos m)
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast hn.symm

end BPSW.CutoffFiber

#check @BPSW.CutoffFiber.reduce_trans
#check @BPSW.CutoffFiber.lift
#check @BPSW.CutoffFiber.iff_one
#check @BPSW.CutoffFiber.Local.weaken
#check @BPSW.CutoffFiber.ratio
#print axioms BPSW.CutoffFiber.reduce_trans
#print axioms BPSW.CutoffFiber.lift
#print axioms BPSW.CutoffFiber.iff_one
#print axioms BPSW.CutoffFiber.Local.weaken
#print axioms BPSW.CutoffFiber.ratio
