import BPSW.MinorArray
import BPSW.MinorTag
import BPSW.MinorAverage

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorFill


open BPSW.MinorArray BPSW.MinorEnd BPSW.MinorCount BPSW.MinorCell BPSW.TagChoice
open BPSW.PairTags BPSW.BandFamily
variable {J b N k v y L V m : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ}

abbrev Tests (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := Arr I P m → EndTest

def pass (F : Tests I P (m+1)) (q : Pick I (m+1)) (X : Arr I P m)
    (f g : Tags I P) (p : Pair) : Prop :=
  F (fill q X g) (total X * product g * p.1.1) p.2.2 ∧
  F (fill q X f) (total X * product f * p.2.1) p.1.2

def Safe (F : Tests I P m) (b W : ℕ) :=
  ∀ X, MinorArray.Unique X → Allowed b W (F X)

theorem select (ha : (tags I P y).Nonempty) :
    ∃ r : ℕ → Tags I P, ∀ a ∈ tags I P y, product (r a) = a := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨g,_,_⟩ := Finset.mem_image.mp hz
  have he (a : ℕ) : ∃ f : Tags I P, a ∈ tags I P y → product f = a := by
    by_cases h : a ∈ tags I P y
    · obtain ⟨f,_,hf⟩ := Finset.mem_image.mp h
      exact ⟨f,fun _ => hf⟩
    exact ⟨g,fun h' => (h h').elim⟩
  choose r hr using he
  exact ⟨r,hr⟩

theorem valid (h : Box b N k v y L V S T D B) {F : Tests I P (m+1)}
    (hF : Safe F b (2^v)) (q : Pick I (m+1)) (X : Arr I P m) (f g : Tags I P)
    (hf : MinorArray.Unique (fill q X f)) (hg : MinorArray.Unique (fill q X g))
    (hf' : 1 < product f) (hg' : 1 < product g)
    (ha : 2^y ≤ product f ∧ product f < 2*2^y)
    (hc : 2^y ≤ product g ∧ product g < 2*2^y) (hac : (product f).Coprime (product g))
    {z : ℤ} (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) :
    (∑ p ∈ layer (product f) (product g) S T D B z,
      if pass F q X f g p then (0:ℝ) else 1) ≤ 2*((2*(L:ℝ)*V/↑(2^y:ℕ))/(b:ℝ)^218) := by
  refine le_trans ?_ (apply_end (by positivity) (hF _ hg) (hF _ hf)
    (left h hf' ha.2 ha.1 (by omega) hc.2 hac hz (total X))
    (right h (by omega) ha.2 hg' hc.2 hc.1 hac hz (total X)))
  refine Finset.sum_le_sum fun p _ => ?_
  unfold pass
  split_ifs <;> exact le_rfl

theorem large (h : Box b N k v y L V S T D B) (hb : 1 ≤ b) : 1 < 2^y := by
  have hy : 0 < y := by
    have hh := h.ylow
    by_contra! hz
    rw [show y = 0 by omega] at hh
    simp at hh
    omega
  exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) hy.ne'

end BPSW.MinorFill

#check @BPSW.MinorFill.select
#check @BPSW.MinorFill.valid
#check @BPSW.MinorFill.large
#print axioms BPSW.MinorFill.select
#print axioms BPSW.MinorFill.valid
#print axioms BPSW.MinorFill.large
