import BPSW.RareMean
import BPSW.SignalTuples
import BPSW.SignalBound

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.RareCount


open BPSW.RarePower BPSW.SignalPhase BPSW.ArcGrid BPSW.SignalBound
variable {A I : Finset ℕ} {Y X J R b y P m K : ℕ} {w : ℕ → ℂ}

theorem markov (E : Finset ℤ) (f : ℤ → ℂ) (hb : 0 < b) (J : ℕ) :
    ((rare b E f).card:ℝ) ≤ (∑ k ∈ E, ‖(f k)^J‖^2) * (b:ℝ)^(704*J) := by
  let F := rare b E f
  have he (k : ℤ) (hk : k ∈ F) : 1 ≤ ‖f k ^ J‖^2 * (b:ℝ)^(704*J) := by
    have hh : 1/(b:ℝ)^352 < ‖f k‖ := (Finset.mem_filter.mp hk).2
    have ht := (div_lt_iff₀ (by positivity)).mp hh
    refine (one_le_pow₀ ht.le (n := J*2)).trans_eq ?_
    rw [mul_pow,norm_pow,← pow_mul,← pow_mul]
    ring
  have hs : F ⊆ E := Finset.filter_subset _ _
  rw [Finset.sum_mul]
  have hw := (Finset.sum_le_sum he).trans (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by positivity))
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hw

theorem bound {G q : ℕ} [NeZero G] [NeZero q] {U : ℕ → Finset ℕ}
    (hA : A ⊆ PairTags.tags I U y) (hI : I.card = K) (hp : ∀ i ∈ I, ∀ p ∈ U i, p.Prime)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (hb : 32 ≤ b) (hX : X = 2^b) (hY : Y = 2^y)
    (hJ : J = b/(y+1)) (hP : P = 100*(b+1)) (hm : m = P*X*b^288)
    (r : ℤ) (z : ZMod q) :
    (rare b (freq m) (short G r P Y A z)).card ≤
      4*P*b^(288+704*J)*(K*J).factorial*2^(J+b%(y+1)) := by
  let F := A.filter fun a : ℕ => (a:ZMod q) = z
  have hf : F ⊆ A := Finset.filter_subset _ _
  have sub : A ⊆ Finset.Ico Y (2*Y) := fun a hx => Finset.mem_Ico.mpr (ha a hx)
  have he := Finset.card_le_card (hf.trans sub)
  rw [Nat.card_Ico] at he
  have hy : 0 < Y := by rw [hY]; positivity
  let u := fun a => peak G r a / (Y:ℂ)
  have hu (a : ℕ) (_ : a ∈ F) : ‖u a‖ = 1/(Y:ℝ) := by
    unfold u
    rw [norm_div,peak,ArcOrtho.norm_char,Complex.norm_natCast]
  have hc : ∀ n : ℕ, (fiber F J n).card ≤ (K*J).factorial :=
    fun n => SignalTuples.bound (n := n) (J := J) (hf.trans hA) hI hp
  have hh := RareMean.bound (by omega : F.card ≤ Y) hu
    (fun a h => ⟨hy.trans_le (ha _ (hf h)).1,(ha _ (hf h)).2.le⟩) hc hb hX hY hJ hP hm
  have hs (k : ℤ) : (∑ a ∈ F, u a * rot P Y k a) = short G r P Y A z k := by
    simp only [short,u,F,div_mul_eq_mul_div,Finset.sum_div]
  simp only [hs] at hh
  have ht := (markov (freq m) (short G r P Y A z) (by omega : 0 < b) J).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  apply Nat.cast_le (α := ℝ) |>.mp
  refine ht.trans_eq ?_
  push_cast
  rw [pow_add (b:ℝ)]
  ring

end BPSW.RareCount

#check @BPSW.RareCount.markov
#check @BPSW.RareCount.bound
#print axioms BPSW.RareCount.markov
#print axioms BPSW.RareCount.bound
