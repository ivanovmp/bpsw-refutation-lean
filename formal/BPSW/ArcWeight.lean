import BPSW.ArcUnique
import BPSW.ArcEstimate
import BPSW.ArcNode

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcWeight


open BPSW.ArcBox BPSW.ArcPack BPSW.PairFiber BPSW.ArcNode
variable {A S T : Finset ℕ} {D B : ℕ → ℝ} {Y b X L R : ℕ}

theorem mass (hb : 1 ≤ b) (hx : X = 2^b) (hL : X ≤ 4*L)
    (hs : S ⊆ Finset.Icc 1 R)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4) (hr : R^2 ≤ X) :
    (∑ l ∈ Finset.Icc 1 X, (F S T D B 1 l)^2) ≤ 128*(L:ℝ)*(b:ℝ)^12 := by
  have hh : Real.log (X:ℝ) ≤ b := by
    rw [hx,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2
  have hn : (1:ℝ) ≤ X := by exact_mod_cast (hx.symm ▸ (Nat.one_le_pow b 2 (by decide)) : 1 ≤ X)
  have hc : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hL' : (X:ℝ) ≤ 4*(L:ℝ) := by exact_mod_cast hL
  have hl := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hn))
    (show 1+Real.log (X:ℝ) ≤ 2*(b:ℝ) by linarith) 4
  refine (PairFiber.bound hd hs (by positivity) hr 1).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hL' (by norm_num : (0:ℝ) ≤ 2)) hl (by positivity)
    (by positivity)) (by positivity : 0 ≤ ((b:ℝ)^4)^2)).trans_eq ?_
  ring

noncomputable def interval (Y L : ℕ) := Finset.Icc (-↑(16*Y*L:ℕ):ℤ) (↑(16*Y*L:ℕ):ℤ)

private theorem loc (hx : 0 < X) (hL : X ≤ 4*L) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (p : ℕ × ℕ) (hp : p ∈ A ×ˢ Finset.Icc 1 X) : 0 ≤ n p ∧ n p ≤ (↑(16*Y*L:ℕ):ℤ) := by
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
  refine ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr ?_⟩
  have := (Finset.mem_Icc.mp hr).2
  exact (Nat.mul_le_mul (ha _ hl).2.le (show 1+p.2 ≤ 8*L by omega)).trans_eq (by ring)

theorem bound {G q : ℕ} [NeZero G] [NeZero q] (c : ℕ) (r : ℤ)
    (hb : 1 ≤ b) (hx : X = 2^b) (hL : X ≤ 4*L) (hY : 0 < Y)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (hc : ∀ a ∈ A, ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v))
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X)
    (hs : S ⊆ Finset.Icc 1 R ∨ T ⊆ Finset.Icc 1 R)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4) (hr : R^2 ≤ X)
    (w : ℤ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ x ∈ box A S T, ∑ y ∈ box A S T, w ((num x:ℤ) - num y) *
      (‖coeff G q c r D B x‖ * ‖coeff G q c r D B y‖)) ≤
      (∑ t ∈ interval Y L, w t) * (128*(L:ℝ)*Y*(b:ℝ)^12) := by
  let d := fun u => |D u|
  let a := fun v => |B v|
  have h0 : 0 < X := hx.symm ▸ (by positivity : 0 < (2:ℕ)^b)
  have he (x : Triple) : ‖coeff G q c r D B x‖ = raw d a x := by
    rw [norm_coeff,abs_mul]; rfl
  have hA : (A.card:ℝ) ≤ Y := by
    have sub : A ⊆ Finset.Ico Y (2*Y) := fun x hx' => Finset.mem_Ico.mpr (ha x hx')
    have he' := Finset.card_le_card sub
    rw [Nat.card_Ico] at he'
    exact_mod_cast (show A.card ≤ Y by omega)
  have hm : (∑ l ∈ Finset.Icc 1 X, (F S T d a 1 l)^2) ≤ 128*(L:ℝ)*(b:ℝ)^12 := by
    rcases hs with hs|ht
    · exact mass hb hx hL hs (fun u hu v hv => by simpa [d,a,abs_mul] using hd u hu v hv) hr
    simp_rw [PairFiber.swap S T d a 1]
    exact mass hb hx hL ht (fun v hv u hu => by
      rw [mul_comm]; simpa [d,a,abs_mul] using hd u hu v hv) hr
  simp only [he]
  refine le_trans (ArcUnique.bound (D := d) (B := a) (fun x hx' => hY.trans_le (ha x hx').1)
    ?_ h w hw (J := interval Y L) ?_) ?_
  · exact fun z hz u hu v hv hn => hc z hz u hu v hv
      (fun he' => hn (by unfold d a; rw [← abs_mul,he',abs_zero]))
  · intro p hp q' hq'
    obtain ⟨h1,h2⟩ := loc h0 hL ha p hp
    obtain ⟨h3,h4⟩ := loc h0 hL ha q' hq'
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · exact mul_le_mul_of_nonneg_left ((mul_le_mul hA hm
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))
        (Finset.sum_nonneg fun _ _ => hw _)

end BPSW.ArcWeight

#check @BPSW.ArcWeight.mass
#check @BPSW.ArcWeight.bound
#print axioms BPSW.ArcWeight.mass
#print axioms BPSW.ArcWeight.bound
