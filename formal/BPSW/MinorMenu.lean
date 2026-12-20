import BPSW.MinorFilter
import BPSW.MinorPieces
import BPSW.MinorTrial

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorMenu


open BPSW.MinorFilter BPSW.MinorArray BPSW.TagChoice BPSW.BandFamily BPSW.BandGrid
variable {J b m y v : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

def drop (A : Arr I P (m+1)) (q : Pick I (m+1)) : Arr I P m :=
  fun j i => A ((q i).succAbove j) i

def trial (A : Arr I P (m+1)) (i : ↥I) : Finset ℕ :=
  (Finset.univ ×ˢ MinorTrial.lowerSet I P i).image
    (fun z => total (drop A z.1) * z.2)

def high (i : ↥I) (f : Tags I P) := ∏ j : ↥I with i.val < j.val, (f j).val

noncomputable def data (J b y : ℕ) (A : Arr I P (m+1)) :
    Menu ↥I (Pick I (m+1) × ℕ) (Arr I P 1) where
  picks := Finset.univ ×ˢ Finset.Icc 1 (2^((y+4)/5))
  first := fun z => z.2 * total (drop A z.1)
  den := 2^((7*y+9)/10)
  pairs := fun i => (trial A i ×ˢ trial A i).filter fun z => z.1 < z.2
  top := fun i X => high i (X 0)
  wt := MinorProb.prob
  scale := fun i => 2^lo J b i.val

theorem partial_size (h : Family J b I P) (f : Tags I P) (S : Finset ↥I) :
    0 < (∏ i ∈ S, (f i).val) ∧ (∏ i ∈ S, (f i).val) ≤ 2^MinorBand.R J b I := by
  have ht := MinorPieces.size h (m:=1) (fun _ => f)
  simp only [total,Fin.prod_univ_one,one_mul] at ht
  refine ⟨Finset.prod_pos fun i _ =>
    (Finset.mem_filter.mp (h.band i i.property (f i).property)).2.pos,?_⟩
  exact (Nat.le_of_dvd ht.1 (Finset.prod_dvd_prod_of_subset _ _ (fun i => (f i).val) (Finset.subset_univ S))).trans ht.2

theorem band_size (h : Family J b I P) (hy : (PairTags.tags I P y).Nonempty) :
    y ≤ MinorBand.R J b I := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
  have ht := partial_size h f Finset.univ
  rw [← (show Nat.log 2 (product f) = y from (Finset.mem_filter.mp hf).2)]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.pow_log_le_self _ ht.1.ne').trans ht.2)

theorem range_trial (h : Family J b I P) (A : Arr I P (m+1)) (i : ↥I) {j : ℕ}
    (hj : j ∈ trial A i) : j ≤ 2^((m+1)*MinorBand.R J b I) := by
  obtain ⟨⟨q,a⟩,hh,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨f,_,he⟩ := Finset.mem_image.mp (Finset.mem_product.mp hh).2
  change MinorTrial.low i f = a at he
  subst a
  rw [add_mul,one_mul,pow_add]
  exact Nat.mul_le_mul (MinorPieces.size h _).2 (partial_size h f _).2

theorem legal (h : Family J b I P) (hy : (PairTags.tags I P y).Nonempty)
    (hv : (m+2)*MinorBand.R J b I ≤ v) (A : Arr I P (m+1)) :
    Legal (data J b y A) (2^v) := by
  let R := MinorBand.R J b I
  refine ⟨?_,by change 0 < 2^((7*y+9)/10); positivity,?_,
    fun i => by change 0 < 2^lo J b i.val; positivity,?_,MinorProb.mass h 1⟩
  · intro z hz
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hz).2
    have hh := MinorPieces.size h (drop A z.1)
    have hy' := band_size h hy
    refine ⟨Nat.mul_pos hl hh.1,(Nat.mul_le_mul hu hh.2).trans ?_⟩
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul] at hv
    omega
  · intro i t p hp
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
    have hh := range_trial h A i (Finset.mem_product.mp hm).2
    have hh' : 0 < high i (t 0) ∧ high i (t 0) ≤ 2^R := partial_size h (t 0) _
    refine ⟨Nat.mul_pos (Nat.sub_pos_of_lt hl) hh'.1,
      (Nat.mul_le_mul ((Nat.sub_le _ _).trans hh) hh'.2).trans ?_⟩
    rw [← pow_add,← Nat.succ_mul]
    exact Nat.pow_le_pow_right (by decide) hv
  intro t
  have hv' : 0 ≤ MinorProb.V I P :=
    Finset.prod_nonneg fun i hi' => zero_le_one.trans (h.size i hi').1
  change 0 ≤ MinorProb.prob t
  unfold MinorProb.prob
  positivity

end BPSW.MinorMenu

#check @BPSW.MinorMenu.partial_size
#check @BPSW.MinorMenu.band_size
#check @BPSW.MinorMenu.range_trial
#check @BPSW.MinorMenu.legal
#print axioms BPSW.MinorMenu.partial_size
#print axioms BPSW.MinorMenu.band_size
#print axioms BPSW.MinorMenu.range_trial
#print axioms BPSW.MinorMenu.legal
