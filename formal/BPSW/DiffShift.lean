import BPSW.GramKernel
import BPSW.DiffCauchy

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.DiffShift


open scoped ComplexConjugate
open BPSW.ArcNode BPSW.ArcSmooth

variable {V B i k : ℕ}

theorem translate {α : Type} [AddCommMonoid α] (hb : B ≤ 2*V) (hi : i ≤ V)
    (f : ℕ → α) :
    (∑ n ∈ Finset.Ioc 0 (2*V), if n+i ∈ Finset.Ioc V B then f (n+i) else 0) =
      ∑ v ∈ Finset.Ioc V B, f v := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n+i) (fun n hn => (Finset.mem_filter.mp hn).2)
    (fun n _ m _ he => by omega) ?_ (fun _ _ => rfl)
  intro v hv
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hv
  have he : v-i+i = v := by omega
  exact ⟨v-i,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,by rw [he]; exact hv⟩,he⟩

noncomputable def line (V B : ℕ) (f : ℕ → ℝ) (i n : ℕ) :=
  if n+i ∈ Finset.Ioc V B then e (f (n+i)) else 0

theorem pair (hb : B ≤ 2*V) (hi : i ≤ V) (hik : i ≤ k) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 (2*V), line V B f i n * conj (line V B f k n)) =
      ∑ v ∈ Finset.Ioc V (B-(k-i)), e (f v - f (v+(k-i))) := by
  rw [← translate (Nat.le_trans (Nat.sub_le B (k-i)) hb) hi]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he : n+i+(k-i) = n+k := by omega
  simp only [line,Finset.mem_Ioc,he]
  split_ifs <;> first | omega | simp only [map_zero, zero_mul, mul_zero] | rw [GramKernel.conj_e,← e_add,sub_eq_add_neg]

theorem bound {Q S L : ℕ} (f : ℕ → ℝ) {R W : ℝ} (hb : B ≤ 2*V) (hq : 0 < Q)
    (hs : Q*S ≤ L) (hl : L ≤ V)
    (hR : 0 ≤ R) (hQ : 1 ≤ (Q:ℝ)*R) (hw : 0 ≤ W) (hW : 4*R ≤ W^2)
    (hoff : ∀ h : ℕ, S ≤ h → h ≤ L →
      ‖∑ v ∈ Finset.Ioc V (B-h), e (f v - f (v+h))‖ ≤ (V:ℝ)*R) :
    ‖∑ n ∈ Finset.Ioc V B, e (f n)‖ ≤ (V:ℝ)*W := by
  have ht (i : ℕ) (hi : i < Q) : i*S ≤ L := (Nat.mul_le_mul_right S hi.le).trans hs
  refine DiffCauchy.bound (fun i => line V B f (i*S)) hq hR hQ hw hW ?_ ?_ ?_
  · intro i hi
    exact translate hb ((ht i hi).trans hl) (fun n => e (f n))
  · intro i hi
    have hc : (Finset.Ioc V B).card ≤ V := by rw [Nat.card_Ioc]; omega
    have he (n : ℕ) : ‖line V B f (i*S) n‖^2 =
        if n+i*S ∈ Finset.Ioc V B then (1:ℝ) else 0 := by
      unfold line
      split <;> simp [norm_e]
    simp only [he]
    rw [translate hb ((ht i hi).trans hl) (fun _ => (1:ℝ)),Finset.sum_const,
      nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr hc
  · intro i hi k hk hik
    rw [pair hb ((ht i hi).trans hl) (Nat.mul_le_mul_right S hik.le)]
    refine hoff _ ?_ ((Nat.sub_le _ _).trans (ht k hk))
    have hg := Nat.mul_le_mul_right S (show i+1 ≤ k from hik)
    rw [Nat.add_mul,one_mul] at hg
    omega

end BPSW.DiffShift

#check @BPSW.DiffShift.translate
#check @BPSW.DiffShift.pair
#check @BPSW.DiffShift.bound
#print axioms BPSW.DiffShift.translate
#print axioms BPSW.DiffShift.pair
#print axioms BPSW.DiffShift.bound
