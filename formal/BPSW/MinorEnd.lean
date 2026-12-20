import BPSW.MinorProbeCount
import BPSW.MinorMask

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorEnd


open BPSW.MinorCount BPSW.MinorCell BPSW.MinorProbe
variable {b N k v y L V a c : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ} {z : ℤ}

abbrev EndTest := ℕ → ℕ → Prop

def Price (E : Finset Pair) (x s : Pair → ℕ) (W : ℕ) (C : ℝ) : Prop :=
  ∀ j A Q : ℕ, 0 < j → j ≤ W → 0 < Q →
    (∑ p ∈ E, if Bad j A Q (x p) (s p) then (1:ℝ) else 0) ≤ C * (4*A/Q)

def Allowed (b W : ℕ) (f : EndTest) : Prop :=
  ∀ E x s C, 0 ≤ C → Price E x s W C →
    (∑ p ∈ E, if f (x p) (s p) then (0:ℝ) else 1) ≤ C/(b:ℝ)^218

theorem swap (a c : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) (z : ℤ)
    (F : Pair → ℝ) :
    (∑ p ∈ layer a c S T D B z, F p.swap) =
      ∑ p ∈ layer c a S T D B (-z), F p := by
  have he (a c : ℕ) (z : ℤ) (p : Pair) (hp : p ∈ layer a c S T D B z) :
      p.swap ∈ layer c a S T D B (-z) := by
    obtain ⟨h0,h1,h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h3,h4⟩ := Finset.mem_product.mp h0
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h4,h3⟩,?_,?_⟩
    · simpa only [wt,Prod.fst_swap,Prod.snd_swap,mul_comm] using h1
    rw [← h2]
    simp only [det,ArcGate.t,Prod.fst_swap,Prod.snd_swap,neg_sub]
  exact Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    (he a c z) (fun p hp => by simpa only [neg_neg] using he c a (-z) p hp)
    (fun p _ => rfl) (fun p _ => rfl) (fun p _ => rfl)

theorem left (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (ha0 : 2^y ≤ a) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) (Δ : ℕ) :
    Price (layer a c S T D B z) (fun p => Δ*c*p.1.1) (fun p => p.2.2)
      (2^v) (2*(L:ℝ)*V/↑(2^y:ℕ)) := by
  intro j A Q hj hj' hQ
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,div_mul_div_comm,
    le_div_iff₀ (by positivity)]
  have he := MinorProbeCount.card (A:=A) h ha ha' ha0 hc hc' hac hz hj hj' hQ Δ
  refine le_trans (b:=(8:ℝ)*L*V*A) ?_ (by exact le_of_eq (by ring))
  exact_mod_cast he

theorem right (h : Box b N k v y L V S T D B)
    (ha : 0 < a) (ha' : a < 2*2^y) (hc : 1 < c) (hc' : c < 2*2^y) (hc0 : 2^y ≤ c)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) (Δ : ℕ) :
    Price (layer a c S T D B z) (fun p => Δ*a*p.2.1) (fun p => p.1.2)
      (2^v) (2*(L:ℝ)*V/↑(2^y:ℕ)) := by
  intro j A Q hj hj' hQ
  have hl := left h hc hc' hc0 ha ha' hac.symm (z:=-z) (by rwa [abs_neg]) Δ j A Q hj hj' hQ
  exact (swap a c S T D B z (fun p => if Bad j A Q (Δ*a*p.1.1) p.2.2 then 1 else 0)).le.trans hl

theorem apply_end {E : Finset Pair} {x s u n : Pair → ℕ} {C : ℝ} {f g : EndTest}
    (hC : 0 ≤ C) (hf : Allowed b v f) (hg : Allowed b v g)
    (hl : Price E x s v C) (hr : Price E u n v C) :
    (∑ p ∈ E, if f (x p) (s p) ∧ g (u p) (n p) then (0:ℝ) else 1) ≤
      2 * (C/(b:ℝ)^218) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hf _ _ _ _ hC hl) (hg _ _ _ _ hC hr))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by split_ifs <;> simp_all

end BPSW.MinorEnd

#check @BPSW.MinorEnd.swap
#check @BPSW.MinorEnd.left
#check @BPSW.MinorEnd.right
#check @BPSW.MinorEnd.apply_end
#print axioms BPSW.MinorEnd.swap
#print axioms BPSW.MinorEnd.left
#print axioms BPSW.MinorEnd.right
#print axioms BPSW.MinorEnd.apply_end
