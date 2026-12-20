import BPSW.MarkCode
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators
open BPSW.MarkNewton BPSW.MarkCode

namespace BPSW.MarkLift

private theorem card_Ico_pow (s : ℕ) :
    (Finset.Ico (0 : ℤ) ((2 : ℤ)^s)).card = 2^s := by
  rw [Int.card_Ico, sub_zero, show (2 : ℤ)^s = (↑((2 : ℕ)^s) : ℤ) by norm_cast,
    Int.toNat_natCast]

private theorem residue_bound {S : Finset ℤ} {A a : ℤ} {m s : ℕ}
    (hS : ∀ z ∈ S, A ≤ z ∧ z < A+(2 : ℤ)^m ∧ a ≡ z [ZMOD (2 : ℤ)^(m-s)]) :
    S.card ≤ 2^s := by
  let Q : ℤ := 2^m
  let M : ℤ := 2^(m-s)
  let f (z : ℤ) := (z-A)/M
  have hM : 0 < M := by unfold M; positivity
  have hbound : Q ≤ (2 : ℤ)^s*M := by
    unfold Q M
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
  have hc : S.card ≤ (Finset.Ico (0 : ℤ) ((2 : ℤ)^s)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro z hz
      have ⟨hl, hh, _⟩ := hS z hz
      have hlt : z-A < Q := by unfold Q; omega
      exact Finset.mem_Ico.mpr
        ⟨Int.ediv_nonneg (sub_nonneg.mpr hl) hM.le, (Int.ediv_lt_iff_lt_mul hM).2 (hlt.trans_le hbound)⟩
    · intro z hz w hw he
      have hzw : z-A ≡ w-A [ZMOD M] :=
        (((hS z hz).2.2.symm.trans (hS w hw).2.2).sub_right A)
      have hz' := Int.emod_add_ediv_mul (z-A) M
      have hw' := Int.emod_add_ediv_mul (w-A) M
      change (z-A)/M = (w-A)/M at he
      rw [hzw.eq, he] at hz'
      have hsub := hz'.symm.trans hw'
      omega
  exact hc.trans_eq (card_Ico_pow s)

private theorem fibre {k m h : ℕ} (hk : 1 ≤ k) (A : ℤ) (F : Finset (Fin k → ℤ))
    (y₀ : Fin k → ℤ)
    (hs : ∀ i j, i ≠ j → ¬(2 : ℤ)^h ∣ y₀ i-y₀ j)
    (hr : ∀ y ∈ F, ∀ i, A ≤ y i ∧ y i < A+(2 : ℤ)^m)
    (hp : ∀ y ∈ F, ∀ i, (2 : ℤ)^m ∣ ∏ j, (y i-y₀ j)) :
    F.card ≤ (k*2^(h*(k-1)))^k := by
  classical
  let s := h*(k-1)
  let I := Finset.Ico A (A+(2 : ℤ)^m)
  let R (i : Fin k) := I.filter fun z => y₀ i ≡ z [ZMOD (2 : ℤ)^(m-s)]
  let S := Finset.univ.biUnion R
  have hR (i : Fin k) : (R i).card ≤ 2^s := by
    apply residue_bound (A := A) (a := y₀ i) (m := m)
    intro z hz
    obtain ⟨hzI, hzM⟩ := Finset.mem_filter.mp hz
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hzI
    exact ⟨hl, hu, hzM⟩
  have hS : S.card ≤ k*2^s :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hR i)).trans_eq (by simp)
  have hsub : F ⊆ Fintype.piFinset (fun _ : Fin k => S) := by
    intro y hy
    refine Fintype.mem_piFinset.mpr fun i => ?_
    obtain ⟨j, hj⟩ := MarkCancel.root hk hs (y i) (hp y hy i)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr (hr y hy i), Int.modEq_iff_dvd.mpr hj⟩⟩
  calc
    _ ≤ (Fintype.piFinset (fun _ : Fin k => S)).card := Finset.card_le_card hsub
    _ = S.card^k := by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Nat.pow_le_pow_left hS _

private theorem card_codes {k : ℕ} (v h : ℕ) (Y : Finset (Fin k → ℤ)) :
    (Y.image (code v h)).card ≤ 2^(v*(∑ i : Fin k, (k-(i.val+1)))+h*k) := by
  classical
  let caps (i : Fin k) := v*(k-(i.val+1))+h
  let V (i : Fin k) := Finset.Ico (0 : ℤ) ((2 : ℤ)^(caps i))
  have hsub : Y.image (code v h) ⊆ Fintype.piFinset V := by
    intro w hw
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr (MarkCode.range v h y i)
  calc
    _ ≤ (Fintype.piFinset V).card := Finset.card_le_card hsub
    _ = ∏ i : Fin k, 2^(caps i) := by
      rw [Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun i _ => card_Ico_pow (caps i)
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      simp only [caps, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Nat.cast_id, Finset.card_univ, Fintype.card_fin, mul_comm k h]

theorem bound {k v h : ℕ} (hk : 1 ≤ k) (hk' : k < 2^h) (A : ℤ)
    (Y : Finset (Fin k → ℤ))
    (hr : ∀ y ∈ Y, ∀ i, A ≤ y i ∧ y i < A+(2 : ℤ)^(v*k))
    (hs : ∀ y ∈ Y, ∀ i j, i ≠ j → ¬(2 : ℤ)^h ∣ y i-y j)
    (hp : ∀ y ∈ Y, ∀ z ∈ Y, ∀ d, 1 ≤ d → d ≤ k →
      power y d ≡ power z d [ZMOD (2 : ℤ)^(v*d)]) :
    Y.card ≤ 2^(v*(∑ i : Fin k, (k-(i.val+1))))*k^k*2^(h*k^2) := by
  classical
  let f := code (k := k) v h
  let L : ℕ := (k*2^(h*(k-1)))^k
  have hF (w : Fin k → ℤ) (hw : w ∈ Y.image f) : (Y.filter fun y => f y = w).card ≤ L := by
    obtain ⟨y₀, hy₀, hyCode⟩ := Finset.mem_image.mp hw
    refine fibre (m := v*k) hk A (Y.filter fun y => f y = w) y₀ (hs y₀ hy₀)
      (fun y hy => hr y (Finset.mem_filter.mp hy).1) ?_
    intro y hy i
    exact MarkCode.dvd_product hk' (hyCode.trans (Finset.mem_filter.mp hy).2.symm)
      (hp y₀ hy₀ y (Finset.mem_filter.mp hy).1) i
  have hExp : h*k + (h*(k-1))*k = h*k^2 := calc
    _ = h*((1+(k-1))*k) := by ring
    _ = _ := by rw [show 1+(k-1)=k by omega, pow_two]
  calc
    _ = ∑ w ∈ Y.image f, (Y.filter fun y => f y = w).card := Finset.card_eq_sum_card_image f Y
    _ ≤ ∑ _w ∈ Y.image f, L := Finset.sum_le_sum hF
    _ = (Y.image f).card*L := by simp
    _ ≤ 2^(v*(∑ i : Fin k, (k-(i.val+1)))+h*k)*L := Nat.mul_le_mul_right _ (card_codes v h Y)
    _ = _ := by
      unfold L
      rw [pow_add, mul_pow, ← pow_mul, ← hExp, pow_add]
      ring

end BPSW.MarkLift

#check @BPSW.MarkLift.bound
#print axioms BPSW.MarkLift.bound
