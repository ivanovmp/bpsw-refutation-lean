import BPSW.TagBound
import BPSW.StairTriangle
import BPSW.StairGeometry

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagStair


open BPSW.TagChoice BPSW.TagBound BPSW.MarkLoss BPSW.StairGrid
open BPSW.StairError BPSW.StairTriangle BPSW.StairPartition

def Cells (N b k Q : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∀ i ∈ indices b k, ∀ j ∈ Finset.range Q,
    Energy N b I P (strip (2^i) Q j)
      (Finset.Ioc (N/edge (2^i) Q j) (2*N/edge (2^i) Q (j+1))) D B

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {N b k q : ℕ} {G D B : ℕ → ℝ} {A : ℝ}

theorem bound (hn : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k)
    (hQ : 2^q ≤ 4*b^2) (ha : 0 ≤ A)
    (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l + 1) = G (l+1))
    (hf : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (he : Cells N b k (2^q) I P D B) :
    |stair N b k (2^q) (term (fun i => G i * Z I P (i-1)) D B)| ≤ 8*A/b := by
  have hb : 0 < b := by omega
  have hn' : 0 < N := by rw [hn]; positivity
  have hN : 2*N = 2^b := by rw [hn,← pow_succ',Nat.sub_add_cancel hb]
  let F := term (fun i => G i * Z I P (i-1)) D B
  let L := (b:ℝ)*(2*(N:ℝ)*A/(b:ℝ)^5)
  have hl : 0 ≤ L := by unfold L; positivity
  have hi (i : ℕ) (hi : i ∈ indices b k) :
      |rectangles N (2^i) (2^q) F| ≤ (↑(2^q:ℕ):ℝ)*L := by
    have hh := (StairBand.bounds hk hi).2.1
    have hqi := hq.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh)
    have hj (j : ℕ) (hj : j ∈ Finset.range (2^q)) :
        |∑ u ∈ strip (2^i) (2^q) j,
          piece N (edge (2^i) (2^q) j) (edge (2^i) (2^q) (j+1)) F u| ≤ L := by
      obtain ⟨hl',hac,_,_⟩ := limits (by positivity : 0 < (2:ℕ)^i) (pow_dvd_pow 2 hqi)
        (Finset.mem_range.mp hj)
      let S := strip (2^i) (2^q) j
      let T := Finset.Ioc (N/edge (2^i) (2^q) j) (2*N/edge (2^i) (2^q) (j+1))
      have hu (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ T) :=
        StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl') hac
          (Finset.mem_Ioc.mp hu).1 (Finset.mem_Ioc.mp hu).2 hv
      have hu' (u : ℕ) (h : u ∈ S) (v : ℕ) (h' : v ∈ T) : u*v-1+1 = u*v := by
        have := hu u h v h'
        omega
      refine le_trans (le_of_eq ?_) (TagBound.bound (G := fun x => G (x+1))
        hb hN ha hp hd hg ?_ ?_ (he i hi j hj))
      · apply congrArg abs
        refine Finset.sum_congr rfl fun u h => Finset.sum_congr rfl fun v h' => ?_
        rw [hu' u h v h']
        rfl
      · intro u h v h'
        have := hu u h v h'
        omega
      · intro u h v h'
        rw [hu' u h v h']
        exact hf _ (Finset.mem_Ioc.mpr (hu u h v h'))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hj).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [stair,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hi)) (by positivity)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hQ' : (↑(2^q:ℕ):ℝ) ≤ 4*(b:ℝ)^2 := by exact_mod_cast hQ
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (Nat.cast_le.mpr (card b k))
    (mul_le_mul_of_nonneg_right hQ' hl) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  unfold L
  field_simp
  all_goals ring

end BPSW.TagStair

#check @BPSW.TagStair.bound
#print axioms BPSW.TagStair.bound
