import BPSW.MomentChild
import BPSW.MomentSquare
import BPSW.MarkLift
import BPSW.MarkRepeat

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MomentFibre


open BPSW.MomentGrid BPSW.MomentMass BPSW.MomentChild BPSW.MomentSquare
variable {k r s v h Z W : ℕ} {a l : ℤ}

noncomputable def T (k Z h : ℕ) :=
  Finset.univ.filter fun u : Rows k Z => MarkRepeat.Good (2^h) u

def price (k v h : ℕ) := 2^(v*Km k)*k^k*2^(h*k^2)

def dest (a l : ℤ) (x : Rows k Z) (p : Rows k Z × Vec k) :=
  row k a l x - row k a l p.1 + p.2

private theorem eq_of_dest (x : Rows k Z) {p q : Rows k Z × Vec k}
    (he : dest a l x p = dest a l x q) :
    p.2 - row k a l p.1 = q.2 - row k a l q.1 := by
  apply add_left_cancel (a:=row k a l x)
  convert he using 1 <;> unfold dest <;> abel

theorem card (hk : 1 ≤ k) (hb : k < 2^h) (hZ : Z ≤ 2^(v*k)) (hl : l ≠ 0)
    (c : Fin (2^v)) (x : Rows k Z) (S : Finset (Rows k Z × Vec k))
    (hm : ∀ p ∈ S, p ∈ T k Z h ×ˢ diffs k s W (a+l*c.val) (l*↑(2^v:ℕ)))
    (he : ∀ p ∈ S, ∀ q ∈ S, dest a l x p = dest a l x q) :
    S.card ≤ price k v h := by
  let f := fun p : Rows k Z × Vec k => moved c.val p.1
  have inj : Set.InjOn f S := by
    intro p hp q hq hf
    have hy : p.1 = q.1 := by
      funext i
      have hh := congrFun hf i
      simp only [f,moved,castRow,sub_left_inj,Int.ofNat_inj] at hh
      exact Fin.ext hh
    have hh := eq_of_dest x (he p hp q hq)
    rw [hy] at hh
    exact Prod.ext hy (sub_left_inj.mp hh)
  rw [← Finset.card_image_of_injOn inj]
  refine MarkLift.bound (v:=v) hk hb (-(c.val:ℤ)) _ ?_ ?_ ?_
  · intro y hy i
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    have hi : ((p.1 i).val:ℤ) < (2:ℤ)^(v*k) := by exact_mod_cast (p.1 i).isLt.trans_le hZ
    unfold f moved castRow
    omega
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact MarkRepeat.sep (Finset.mem_filter.mp (Finset.mem_product.mp (hm p hp)).1).2 c.val
  intro y hy z hz d _ hd
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  have ht := relation hl c (Finset.mem_product.mp (hm p hp)).2
    (Finset.mem_product.mp (hm q hq)).2 (eq_of_dest x (he p hp q hq)) d hd
  simpa only [Nat.cast_pow,Nat.cast_ofNat,← pow_mul] using ht

theorem one (hk : 1 ≤ k) (hb : k < 2^h) (hZ : Z ≤ 2^(v*k)) (hl : l ≠ 0)
    (hz : Z = 2^v*W) (c : Fin (2^v)) (x : Rows k Z) (g : Vec k → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (∑ p ∈ T k Z h ×ˢ diffs k s W (a+l*c.val) (l*↑(2^v:ℕ)), g (dest a l x p)) ≤
    (price k v h:ℝ) * ∑ η ∈ diffs k (k+s) Z a l, g η := by
  let U := T k Z h ×ˢ diffs k s W (a+l*c.val) (l*↑(2^v:ℕ))
  have maps (p) (hp : p ∈ U) : dest a l x p ∈ diffs k (k+s) Z a l :=
    include_child hz c x p.1 (Finset.mem_product.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun p => g (dest a l x p)),Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  let V := U.filter fun p => dest a l x p = η
  have hc : V.card ≤ price k v h :=
    card hk hb hZ hl c x V (s:=s) (W:=W) (a:=a) (fun _ hp => (Finset.mem_filter.mp hp).1)
      (fun _ hp _ hq => (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  calc
    _ = ∑ _p ∈ V, g η := Finset.sum_congr rfl fun p hp => congrArg g (Finset.mem_filter.mp hp).2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hg _)

theorem mass_step (hk : 1 ≤ k) (hb : k < 2^h) (hZ : Z ≤ 2^(v*k)) (hl : l ≠ 0)
    (hz : Z = 2^v*W) (c : Fin (2^v)) (w : Grid k r → ℝ) (s : ℕ) (a : ℤ) :
    mass (MomentSquare.next w (T k Z h) a l) s W (a+l*c.val) (l*↑(2^v:ℕ)) ≤
    (Z:ℝ)^k * price k v h * mass w (k+s) Z a l := by
  let U := T k Z h
  let D := diffs k s W (a+l*c.val) (l*↑(2^v:ℕ))
  let g := fun η => ‖MomentMass.fourier w η‖
  have hc : U.card ≤ Z^k := by
    simpa only [Rows,Fintype.card_fun,Fintype.card_fin] using Finset.card_le_univ U
  have hpos : 0 ≤ mass w (k+s) Z a l := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc
    _ ≤ ∑ η ∈ D, ∑ uv ∈ U ×ˢ U, g (row k a l uv.1 - row k a l uv.2 + η) := by
      refine Finset.sum_le_sum fun η _ => ?_
      rw [shift]
      exact norm_sum_le _ _
    _ = ∑ x ∈ U, ∑ p ∈ U ×ˢ D, g (dest a l x p) := by
      rw [Finset.sum_comm,Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_product]
      rfl
    _ ≤ ∑ _x ∈ U, (price k v h:ℝ) * mass w (k+s) Z a l :=
      Finset.sum_le_sum fun x _ => one (a:=a) hk hb hZ hl hz c x g (fun _ => norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end BPSW.MomentFibre

#check @BPSW.MomentFibre.card
#check @BPSW.MomentFibre.one
#check @BPSW.MomentFibre.mass_step
#print axioms BPSW.MomentFibre.card
#print axioms BPSW.MomentFibre.one
#print axioms BPSW.MomentFibre.mass_step
