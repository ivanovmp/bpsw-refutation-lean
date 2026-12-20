import BPSW.NumberFrame

set_option Elab.async false
set_option exponentiation.threshold 11000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.CutoffMenu
open BPSW.BoxClosure

namespace BPSW.NumberOuter

variable {s d r m A J R : ℕ}

abbrev Numbers (s d r m : ℕ) :=
  PrimeStage.Scalars (X s m+1) (T s m) (Z s d m) (BoxDyadic.B s m)
    (W s m^2) (cap s r m) (W s m)

structure Family (s d r R A v j m : ℕ) (u : Menu J) where
  data : Numbers s d r m
  width_eq : data.D = width d
  N_eq : data.N = N s R m
  j_eq : data.j = bits s m
  Y_eq : data.Y = W s m
  tests : ∀ i : Fin J, Nonempty (CleanPackage.Test data u A (W s m) v j i)

theorem spread (p : Parameters s d) :
    ∀ᶠ m : ℕ in atTop, (2^(32*s))^(2^(32*s))*(X s m+1)^2 ≤ W s m^(32*s) := by
  filter_upwards [eventually_ge_atTop ((2^(32*s))^(2^(32*s))*4),
    eventually_ge_atTop 1] with m hh hm
  obtain ⟨hw,_,hl,hx⟩ := initial p hm
  have he : m ≤ X s m := (Nat.lt_two_pow_self (n := m)).le.trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans hx)
  have hr : W s m^(32*s) = (X s m)^4 := by
    rw [(powers s m).2.1,← pow_mul]
    congr 1; ring
  rw [hr]
  have hu : X s m+1 ≤ 2*X s m := by omega
  calc
    _ ≤ (2^(32*s))^(2^(32*s))*(2*X s m)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
    _ = ((2^(32*s))^(2^(32*s))*4)*(X s m)^2 := by rw [mul_pow,← mul_assoc]; rfl
    _ ≤ (X s m)^2*(X s m)^2 := Nat.mul_le_mul_right _
      (hh.trans (he.trans (Nat.le_self_pow (by decide) _)))
    _ = _ := by rw [← pow_add]

def Task (s d r : ℕ) : Prop :=
  ∃ A : ℕ, 2 ≤ A ∧ ∀ R : ℕ, 0 < R → ∃ t : ℕ, ∀ J : ℕ, ∀ u : Menu J,
    (∀ i, t ≤ u.n i) → ∃ j : ℕ, ∀ᶠ m : ℕ in atTop,
      ∃ v : ℕ, m ≤ v ∧ Nonempty (Family s d r R A v j m u)

theorem sizes (p : Good s d r) (ht : Task s d r) (δ : ℝ) (hδ : 0 < δ) :
    Sizes d (r+4) s δ := by
  obtain ⟨A,hA,hR⟩ := ht
  obtain ⟨D₀,ε,hD,hε,h⟩ := NumberFrame.choose p.toParameters hδ
  refine ⟨A,width d,D₀,ε,hA,hD,hε,?_⟩
  intro J _
  obtain ⟨R,hr,hc⟩ := h J
  obtain ⟨t,hu⟩ := hR R hr
  refine ⟨t,?_⟩
  intro u ht'
  obtain ⟨j,hj⟩ := hu J u ht'
  refine ⟨j,?_⟩
  filter_upwards [hj,hc,spread p.toParameters,eventually_ge_atTop (u.L^2),
    eventually_ge_atTop 1] with m hf hm hw hl hm'
  obtain ⟨v,hv,⟨b⟩⟩ := hf
  obtain ⟨hW,_,he,_⟩ := initial p.toParameters hm'
  obtain ⟨hz,hx,_⟩ := NumberBase.compare p.toParameters hm'
  have hg := gap p hm'
  have hL : u.L^2 ≤ Z s d m := (hl.trans (Nat.lt_two_pow_self (n := m)).le).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hz))
  have hs : 0 < s := by have := p.big; have := p.wide; omega
  have hZ : 0 < Z s d m := lt_of_lt_of_le (by positivity) hz
  refine ⟨v,hv,⟨⟨W s m^2,cap s r m,W s m,8*s,step s m,32*s,W s m,b.data,
    b.width_eq,by exact_mod_cast hW,?_,hL,by positivity,hw,hg.2.2.1,hg.2.2.2.2.2,?_,b.tests⟩⟩⟩
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hx.trans (Nat.le_succ _)
  rw [b.width_eq,b.j_eq,b.Y_eq,b.N_eq]
  exact hm

end BPSW.NumberOuter

#check @BPSW.NumberOuter.spread
#check @BPSW.NumberOuter.sizes
#print axioms BPSW.NumberOuter.spread
#print axioms BPSW.NumberOuter.sizes
