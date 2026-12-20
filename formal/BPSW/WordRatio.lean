import BPSW.WordPower
import BPSW.TestPure

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.TestExceptional

namespace BPSW.WordRatio

variable {ι β : Type*} {M : Finset β}

theorem order_le (a b F : Finset ℕ) (u v : Word)
    (hu : ∀ p ∉ a ∪ F, u p = 1) (hv : ∀ p ∉ b ∪ F, v p = 1) :
    (∏ p ∈ a ∪ b, orderOf ((u / v) p)) ≤
      (∏ p ∈ a ∪ F, orderOf (u p)) * (∏ p ∈ b ∪ F, orderOf (v p)) := by
  letI : ∀ p, Fintype (WordPower.C p) := fun _ => Fintype.ofFinite _
  have ext (I J : Finset ℕ) (z : Word) (hz : ∀ p ∉ J, z p = 1) :
      (∏ p ∈ I, orderOf (z p)) ≤ ∏ p ∈ J, orderOf (z p) := by
    calc
      _ = ∏ p ∈ I ∩ J, orderOf (z p) := by
        symm
        apply Finset.prod_subset Finset.inter_subset_left
        intro p hp hn
        rw [hz p (fun h => hn (Finset.mem_inter.mpr ⟨hp,h⟩)), orderOf_one]
      _ ≤ _ := Nat.le_of_dvd (Finset.prod_pos fun p _ => orderOf_pos (z p))
        (Finset.prod_dvd_prod_of_subset (I ∩ J) J (fun p => orderOf (z p)) Finset.inter_subset_right)
  exact (OrderRatio.ratio_le (G := WordPower.C) (a ∪ b) u v).trans
    (Nat.mul_le_mul (ext _ _ _ hu) (ext _ _ _ hv))

theorem off (a b F : Finset ℕ) (u v : Word)
    (hu : ∀ p ∉ a ∪ F, u p = 1) (hv : ∀ p ∉ b ∪ F, v p = 1)
    (he : ∀ p ∈ F, u p = v p) :
    ∀ p ∉ a ∪ b, (u / v) p = 1 := by
  intro p hp
  rw [Pi.div_apply, div_eq_one]
  by_cases h : p ∈ F
  · exact he p h
  · obtain ⟨hna,hnb⟩ := Finset.notMem_union.mp hp
    rw [hu p (by simp [hna,h]), hv p (by simp [hnb,h])]

theorem near (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (x y : Word) (t r : ι → ℂ) (hr : ∀ i, ‖r i‖ = 1) (i : ι) :
    ‖readWord l u (t / r) (x / y) i - 1‖ ≤
      ‖readWord l u t x i - 1‖ + ‖readWord l u r y i - 1‖ := by
  have hn : ‖readWord l u r y i‖ = 1 := by
    unfold readWord
    rw [norm_mul, hr, one_mul, norm_prod]
    exact Finset.prod_eq_one fun p _ => (y p).norm_apply _
  have hne := norm_ne_zero_iff.mp (by rw [hn]; norm_num : ‖readWord l u r y i‖ ≠ 0)
  have he : readWord l u (t / r) (x / y) i =
      readWord l u t x i / readWord l u r y i := by
    unfold readWord
    simp only [Pi.div_apply, AddChar.div_apply, AddChar.map_neg_eq_inv, ← div_eq_mul_inv, Finset.prod_div_distrib, div_mul_div_comm]
  rw [he, div_sub_one hne, norm_div, hn, div_one]
  simpa only [norm_sub_rev (1 : ℂ)] using
    norm_sub_le_norm_sub_add_norm_sub (readWord l u t x i) 1 (readWord l u r y i)

end BPSW.WordRatio

#check @BPSW.WordRatio.order_le
#check @BPSW.WordRatio.off
#check @BPSW.WordRatio.near
#print axioms BPSW.WordRatio.order_le
#print axioms BPSW.WordRatio.off
#print axioms BPSW.WordRatio.near
