import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped Classical

namespace BPSW.MinorNear

abbrev Pos := ℕ × ℕ

def det (x y : Pos) : ℤ := (x.1 : ℤ)*y.2 - (x.2 : ℤ)*y.1

def Near (U H a : ℕ) (x y : Pos) : Prop :=
  U^2*(det x y).natAbs ≤ 2*a*H*x.1*y.1

theorem one {U H : ℕ} {x y : Pos} (hx : U ≤ x.1) (hy : U ≤ y.1)
    (hd : (det x y).natAbs ≤ 2*H) : Near U H 1 x y := by
  unfold Near
  calc
    _ ≤ (U*U)*(2*H) := by rw [pow_two]; exact Nat.mul_le_mul_left _ hd
    _ ≤ (x.1*y.1)*(2*H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)
    _ = _ := by ring

theorem add {U H a b : ℕ} {x y z : Pos} (hy : 0 < y.1)
    (hxy : Near U H a x y) (hyz : Near U H b y z) : Near U H (a+b) x z := by
  have he : (y.1 : ℤ)*det x z = (z.1 : ℤ)*det x y + (x.1 : ℤ)*det y z := by
    unfold det
    ring
  have ht : y.1*(det x z).natAbs ≤ z.1*(det x y).natAbs + x.1*(det y z).natAbs := by
    have hh := Int.natAbs_add_le ((z.1 : ℤ)*det x y) ((x.1 : ℤ)*det y z)
    rw [← he] at hh
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hh
  unfold Near at hxy hyz ⊢
  apply Nat.le_of_mul_le_mul_left _ hy
  calc
    _ = U^2*(y.1*(det x z).natAbs) := by ring
    _ ≤ U^2*(z.1*(det x y).natAbs + x.1*(det y z).natAbs) := Nat.mul_le_mul_left _ ht
    _ = z.1*(U^2*(det x y).natAbs) + x.1*(U^2*(det y z).natAbs) := by ring
    _ ≤ z.1*(2*a*H*x.1*y.1) + x.1*(2*b*H*y.1*z.1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hxy) (Nat.mul_le_mul_left _ hyz)
    _ = _ := by ring

private theorem recover {U : ℕ} {x y z : Pos} (hx : 0 < x.1) (hc : x.1.Coprime x.2)
    (hy : U ≤ y.1) (hz : U ≤ z.1) (he : det x y = det x z)
    (hd : (y.1-U)/x.1 = (z.1-U)/x.1) : y = z := by
  have hm : y.1-U ≡ z.1-U [MOD x.1] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    apply Nat.modEq_iff_dvd.mpr
    use (z.2 : ℤ) - y.2
    unfold det at he
    push_cast [Nat.cast_sub hy, Nat.cast_sub hz]
    linear_combination he
  have hv := Nat.mod_add_div (y.1-U) x.1
  rw [show (y.1-U)%x.1 = (z.1-U)%x.1 from hm, hd, Nat.mod_add_div] at hv
  have h₁ : y.1 = z.1 := by omega
  have hi : (x.1 : ℤ)*y.2 = (x.1 : ℤ)*z.2 := by
    unfold det at he
    rw [h₁] at he
    exact sub_left_inj.mp he
  exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left hx (by exact_mod_cast hi))

theorem card (U H q : ℕ) (x : Pos) (S : Finset Pos)
    (hU : 0 < U) (hc : x.1.Coprime x.2) (hx : U ≤ x.1 ∧ x.1 ≤ 16*U)
    (hS : ∀ y ∈ S, U ≤ y.1 ∧ y.1 ≤ 16*U ∧ Near U H q x y) :
    S.card ≤ 16*(1024*q*H+1) := by
  let B := 512*q*H
  let T := (Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ Finset.range 16
  let enc (y : Pos) := (det x y, (y.1-U)/x.1)
  have hxpos := hU.trans_le hx.1
  have hmap (y : Pos) (hy : y ∈ S) : enc y ∈ T := by
    obtain ⟨hl, hh, hn⟩ := hS y hy
    have hbound : (det x y).natAbs ≤ B := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < U^2 from Nat.pow_pos hU)
      calc
        _ ≤ 2*q*H*x.1*y.1 := hn
        _ ≤ 2*q*H*(16*U)*(16*U) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hx.2) hh
        _ = _ := by unfold B; ring
    have habs : |det x y| ≤ (B : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hbound
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp habs), ?_⟩
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hxpos).mpr
    have hu := hx.1
    omega
  have hinj : Set.InjOn enc (↑S : Set Pos) := by
    intro y hy z hz he
    exact recover hxpos hc (hS y hy).1 (hS z hz).1
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hI : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2*B+1 := by
    rw [Int.card_Icc]
    omega
  calc
    S.card ≤ T.card := Finset.card_le_card_of_injOn enc hmap hinj
    _ = (2*B+1)*16 := by
      dsimp only [T]
      rw [Finset.card_product, Finset.card_range, hI]
    _ = _ := by unfold B; ring

end BPSW.MinorNear

#check @BPSW.MinorNear.one
#check @BPSW.MinorNear.add
#check @BPSW.MinorNear.card
#print axioms BPSW.MinorNear.one
#print axioms BPSW.MinorNear.add
#print axioms BPSW.MinorNear.card
