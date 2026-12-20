import BPSW.CutoffCarrier

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.CutoffFiber BPSW.CutoffMass BPSW.CutoffCarrier
open BPSW.PrimeInput BPSW.PrimeProduct BPSW.MasterCrt

namespace BPSW.CutoffGood

variable {J Z j D A X T B H N : ℕ} {s : Menu J} {ε Y : ℝ} {u : Supply X T Z X}

def good (s : Menu J) (A Z X : ℕ) (k : Fin J) (i : ℕ) : Prop :=
  (∏ r ∈ large Z X i, Nat.gcd (r-1) (s.E k))^A ≤ 2^(s.n k)

theorem best (I : Finset ℕ) (hJ : 0 < J)
    (hc : (I.filter fun i => fails s A (large Z X i)).card + J*N ≤ I.card) :
    ∃ k : Fin J, N ≤ (I.filter (good s A Z X k)).card := by
  let G (k : Fin J) := I.filter (good s A Z X k)
  let F := I.filter fun i => fails s A (large Z X i)
  have he : I ⊆ F ∪ Finset.univ.biUnion G := by
    intro i hi
    by_cases h : fails s A (large Z X i)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    unfold fails at h
    push Not at h
    obtain ⟨k,hk⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hi,hk⟩⟩)
  have hn : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0,hJ⟩,Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => (G j).card) hn
  have hh : J*N ≤ J*(G k).card := by
    refine Nat.le_of_add_le_add_left (hc.trans ((Finset.card_le_card he).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))))
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum hk).trans_eq ?_)
    simp
  exact ⟨k,Nat.le_of_mul_le_mul_left hh hJ⟩

theorem select (h : Window u B H) (hd : H < Z^(D+1)) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/H) (hl : s.L^2 ≤ Z) (hj : X ≤ Z*2^j)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε)
    (hJ : 0 < J) (hN : 0 < N)
    (hc : feeAll X D Z j Y ε + (J:ℝ)*N ≤ u.I.card) :
    ∃ (k : Fin J) (v : Supply X T Z X), v.I ⊆ u.I ∧ N ≤ v.I.card ∧
      Window v B H ∧ ∀ i ∈ v.I, good s A Z X k i := by
  have he := (add_le_add (loss h hd hy hx hl hj hs) le_rfl).trans hc
  obtain ⟨k,hk⟩ := best (s := s) (Z := Z) (X := X) (A := A) (N := N) u.I hJ
    (by exact_mod_cast he)
  let W := u.I.filter (good s A Z X k)
  have hw : W ⊆ u.I := Finset.filter_subset _ _
  have hn : W.Nonempty := Finset.card_pos.mp (hN.trans_le hk)
  have ht (i) (hi : i ∈ W) : modulus (large Z X i) ≤ X :=
    (Nat.le_of_dvd (Nat.succ_pos i) ((dvd_mul_left _ _).trans
      (PrimeProduct.divides T Z X i))).trans (u.interval i (hw hi)).1
  exact ⟨k,restrict u hw hn ht,hw,hk,
    ⟨fun i hi => h.single i (hw hi),fun i hi => h.joint i (hw hi)⟩,
    fun _ hi => (Finset.mem_filter.mp hi).2⟩

end BPSW.CutoffGood

#check @BPSW.CutoffGood.best
#check @BPSW.CutoffGood.select
#print axioms BPSW.CutoffGood.best
#print axioms BPSW.CutoffGood.select
