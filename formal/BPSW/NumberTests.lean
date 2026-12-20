import BPSW.NumberScalars

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor

namespace BPSW.NumberTests

open BPSW.NumberScalars BPSW.NumberOuter BPSW.CutoffMenu

variable {s d r : ℕ}

def Compatible (s d r : ℕ) : Prop :=
  ∃ A : ℕ, 2 ≤ A ∧ ∀ R M : ℕ, 0 < R → 0 < M →
    ∃ F t : ℕ, 0 < F ∧ ∀ J : ℕ, ∀ u : Menu J, (∀ i, t ≤ u.n i) →
      ∃ j : ℕ, ∀ᶠ m : ℕ in atTop, ∃ v b l q : ℕ, m ≤ v ∧
        ∀ x : Numbers s d r m, Shape F R M b l q x →
          ∀ i : Fin J, Nonempty (CleanPackage.Test x u A (W s m) v j i)

def Budget : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ r : ℕ, 1000 ≤ r ∧
    ∃ᶠ s : ℕ in atTop, Good s d r ∧ Compatible s d r

theorem task (p : Good s d r) (hr : 1000 ≤ r) (hc : Compatible s d r) :
    Task s d r := by
  obtain ⟨A,hA,h⟩ := hc
  refine ⟨A,hA,?_⟩
  intro R hR
  obtain ⟨M,hM⟩ := exists_constant s d R
  obtain ⟨F,t,hf,hu⟩ := h R M hR hM.1
  refine ⟨t,?_⟩
  intro J u ht
  obtain ⟨j,hj⟩ := hu J u ht
  refine ⟨j,?_⟩
  filter_upwards [hj,build p hr hf hR hM] with m he hb
  obtain ⟨v,b,l,q,hv,hq⟩ := he
  obtain ⟨x,hx⟩ := hb b l q
  exact ⟨v,hv,⟨⟨x,hx.D,hx.pool,hx.j,hx.Y,hq x hx⟩⟩⟩

theorem numerical (h : Budget) : BoxClosure.Numerical := by
  apply Filter.Eventually.frequently
  filter_upwards [h] with d hd
  obtain ⟨r,hr,hs⟩ := hd
  refine ⟨r+4,?_⟩
  exact hs.mono fun s hx =>
    ⟨hx.1.toParameters,fun δ hδ => NumberOuter.sizes hx.1 (task hx.1 hr hx.2) δ hδ⟩

theorem not_correct_ss (h : BoxClosure.PrimeMass) (hn : Budget) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  BoxClosure.not_correct_ss h (numerical hn)

end BPSW.NumberTests

#check @BPSW.NumberTests.task
#check @BPSW.NumberTests.numerical
#check @BPSW.NumberTests.not_correct_ss
#print axioms BPSW.NumberTests.task
#print axioms BPSW.NumberTests.numerical
#print axioms BPSW.NumberTests.not_correct_ss
