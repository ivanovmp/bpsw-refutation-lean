import BPSW.ScoreInverse
import BPSW.ScoreEuler
import BPSW.ScoreRate
import BPSW.ScoreToll

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ShortPair BPSW.ScoreInverse BPSW.PrimeInput
open BPSW.ScoreEstimate

namespace BPSW.ScoreBand

variable {T Y Z z B j K : ℕ} {S R : Finset ℕ}

def init (y : ℕ) := (Finset.Icc 1 y).filter Nat.Prime

theorem mem_init {p : ℕ} : p ∈ init Y ↔ p.Prime ∧ p ≤ Y := by
  simp only [init,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨fun ⟨⟨_,h⟩,hp⟩ => ⟨hp,h⟩,fun ⟨hp,h⟩ => ⟨⟨hp.pos,h⟩,hp⟩⟩

theorem band {p : ℕ} (ht : 3 ≤ T) : p ∈ mid T Y ↔ p.Prime ∧ T < p ∧ p ≤ Y := by
  simp only [mid,Finset.mem_filter,mem_low]
  exact ⟨fun ⟨⟨h,_,l⟩,k⟩ => ⟨h,k,l⟩,fun ⟨h,k,l⟩ => ⟨⟨h,ht.trans k.le,l⟩,k⟩⟩

theorem start (z : ℕ) : Primes (mid 3 z) ∧ ∀ q ∈ mid 3 z, 5 ≤ q := by
  refine ⟨fun _ h => ((band le_rfl).mp h).1,?_⟩
  intro q hq
  obtain ⟨hp,hl,_⟩ := (band le_rfl).mp hq
  have hh : q ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  omega

theorem times (ht : 3 ≤ T) (hy : T ≤ Y) :
    euler (init T) * euler (mid T Y) = euler (init Y) := by
  have he : init Y = init T ∪ mid T Y := by
    ext p
    rw [Finset.mem_union,mem_init,mem_init,band ht]
    constructor
    · rintro ⟨hp,hp'⟩
      rcases le_or_gt p T with h|h
      · exact Or.inl ⟨hp,h⟩
      exact Or.inr ⟨hp,h,hp'⟩
    rintro (⟨hp,h⟩|⟨hp,_,h⟩)
    · exact ⟨hp,h.trans hy⟩
    exact ⟨hp,h⟩
  have hd : Disjoint (init T) (mid T Y) := Finset.disjoint_left.mpr
    fun _ h h' => ((band ht).mp h').2.1.not_ge (mem_init.mp h).2
  rw [he,euler,euler,euler,Finset.prod_union hd]

theorem price_band (ht : 3 ≤ T) (hy : T ≤ Y) :
    euler (mid T Y) ≤ top T / Real.log ((Y:ℝ)+1) := by
  have hp : Primes (init T) := fun _ h => (mem_init.mp h).1
  have hh := lower (by omega : 1 < T) hp (fun _ h => (mem_init.mp h).2)
  have he : Primes (mid T Y) := fun _ h => ((band ht).mp h).1
  have hk : 0 < (Y:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := Real.log_pos (by linarith : 1 < (Y:ℝ)+1)
  have hx : 0 ≤ top T := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega) : (1:ℝ) ≤ T)
    unfold top
    positivity
  have hm : euler (init Y) * Real.log ((Y:ℝ)+1) ≤ 1 := ScoreEuler.bound Y
  rw [le_div_iff₀ hl]
  refine (le_mul_of_one_le_left (mul_nonneg (pos he).le hl.le) hh).trans ?_
  rw [mul_assoc,← mul_assoc (euler _),times ht hy]
  exact mul_le_of_le_one_right hx hm

noncomputable def fee (T Y z B K j : ℕ) :=
  top 3 / Real.log ((z:ℝ)+1) *
    (2^K * Real.sqrt (top T / Real.log ((Y:ℝ)+1)) + 96*(j:ℝ)/Real.log B)

theorem bound (ht : 3 ≤ T) (hy : T ≤ Y) (hz : Y ≤ Z) (hs : Z ≤ z)
    (hb : 1 < B) (hj : Z ≤ 2^j) (K : ℕ) :
    rate T Z B K (mid 3 z) (mid T Y) ≤ fee T Y z B K j := by
  obtain ⟨hp,hq⟩ := start z
  have hi : mid T Y ⊆ mid 3 z := by
    intro q h
    obtain ⟨h,lo,up⟩ := (band ht).mp h
    exact (band le_rfl).mpr ⟨h,ht.trans_lt lo,up.trans (hz.trans hs)⟩
  have hn : 0 ≤ model (mid 3 z) (scale ∅) :=
    Finset.prod_nonneg fun q h => sub_nonneg.mpr
      ((point ∅ (hp q h) (hq q h)).2.1.trans (by norm_num))
  have hl := (ScoreRate.base hp hq).trans (price_band (T := 3) le_rfl
    (ht.trans (hy.trans (hz.trans hs))))
  have hu := (ScoreRate.discount hp hq hi).trans (mul_le_mul hl
    (Real.sqrt_le_sqrt (price_band ht hy)) (Real.sqrt_nonneg _) (hn.trans hl))
  have hd : 0 ≤ 96 * (j:ℝ) / Real.log B :=
    div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hb.le))
  rw [rate,fee,mul_add,mul_left_comm _ ((2:ℝ)^K)]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    ((mul_le_mul_of_nonneg_left (ScoreToll.bound ht hb hj) hn).trans
      (mul_le_mul_of_nonneg_right hl hd))

end BPSW.ScoreBand

#check @BPSW.ScoreBand.mem_init
#check @BPSW.ScoreBand.band
#check @BPSW.ScoreBand.start
#check @BPSW.ScoreBand.times
#check @BPSW.ScoreBand.price_band
#check @BPSW.ScoreBand.bound
#print axioms BPSW.ScoreBand.mem_init
#print axioms BPSW.ScoreBand.band
#print axioms BPSW.ScoreBand.start
#print axioms BPSW.ScoreBand.times
#print axioms BPSW.ScoreBand.price_band
#print axioms BPSW.ScoreBand.bound
