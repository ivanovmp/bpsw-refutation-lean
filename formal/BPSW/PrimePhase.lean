import BPSW.PrimeProduct
import BPSW.PrimeStratum

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimeInput BPSW.PrimeDraw BPSW.PrimeProduct

namespace BPSW.PrimePhase

variable {X T Z A H B W k R n : ℕ} {u : Supply X T Z X}

noncomputable def marginalRate (A B H W R : ℕ) :=
  max (1/(W * (A:ℝ))) ((R:ℝ)/(W*B*(H:ℝ)))

structure Block (u : Supply X T Z X) (A B H W n : ℕ) where
  R : ℕ
  old : Supply X T Z R
  sub : old.I ⊆ u.I
  size : u.I.card ≤ n*old.I.card
  hp : 0 < R
  cap : R ≤ H
  top : ∀ i ∈ old.I, modulus (large Z R i) ≤ R
  v : Marginal old
  eq : v.ρ = marginalRate A B H W R
  spread : ∀ i ∈ old.I, 2^(plus Z i ∪ minus Z i).card ≤ W

theorem lower (h : Window u A H) (ha : 0 < A) (hh : 0 < H) (hb : 1 < B)
    (hw : 0 < W) {i : ℕ} (hi : i ∈ u.I) (hr : R ≤ B * modulus (large Z X i)) :
    marginalRate A B H W R * W * modulus (medium T Z i) ≤ (T:ℝ)^(medium T Z i).card := by
  have hl : (modulus (medium T Z i):ℝ) ≤ A * (T:ℝ)^(medium T Z i).card := by
    exact_mod_cast h.single i hi
  have hj : (R:ℝ) * modulus (medium T Z i) ≤
      B * (H * (T:ℝ)^(medium T Z i).card) := by
    have hu := (Nat.mul_le_mul_right (modulus (medium T Z i)) hr)
    rw [mul_assoc,mul_comm (modulus (large Z X i))] at hu
    exact_mod_cast hu.trans (Nat.mul_le_mul_left _ (h.joint i hi))
  have hb' : 0 < B := by omega
  rw [marginalRate,max_mul_of_nonneg _ _ (Nat.cast_nonneg _),
    max_mul_of_nonneg _ _ (Nat.cast_nonneg _),max_le_iff]
  constructor
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [hj]

theorem select (h : Window u A H) (ha : 0 < A) (hh : 0 < H) (hx : H ≤ X)
    (hb : 1 < B) (hn : H < B^n) (hk : 0 < k) (hw : 0 < W)
    (hs : (2^k)^(2^k)*X^2 ≤ W^k) :
    Nonempty (Block u A B H W n) := by
  obtain ⟨U,hU,hu,hsize,r,hr,hup,ht⟩ := PrimeStratum.select
    (fun i => modulus (large Z X i)) u.nonempty hb hn
    (fun i hi => ⟨PrimeProduct.pos _ _ _,PrimeProduct.cap h hi⟩)
  let g := PrimeProduct.restrict u hU hu (R := r) (fun i hi => (ht i hi).1)
  have hp : 0 < marginalRate A B H W r :=
    lt_of_lt_of_le (by positivity : 0 < (1:ℝ)/(W*(A:ℝ))) (le_max_left _ _)
  let v := PrimeSpread.marginal g hk hs hp
    (fun i hi => lower h ha hh hb hw (hU hi) (ht i hi).2)
  exact ⟨⟨r,g,hU,hsize,hr,hup,fun i hi => (PrimeProduct.sub (hup.trans hx) Z i).trans
    (ht i hi).1,v,rfl,fun _ hi => PrimeSpread.width g hk hs hi⟩⟩

end BPSW.PrimePhase

#check @BPSW.PrimePhase.lower
#check @BPSW.PrimePhase.select
#print axioms BPSW.PrimePhase.lower
#print axioms BPSW.PrimePhase.select
