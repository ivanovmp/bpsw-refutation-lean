import BPSW.NumberWindow

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.PrimeStage BPSW.CleanBand

namespace BPSW.LineSpace

variable {X V n h l s D r g p τ b k L : ℕ}

theorem room (C : HitTorsion.Control V)
    (hx : X ≤ 2^n) (hh : h = r/(4*n)) (hg : 100*g ≤ r)
    (hc : ∀ j, C.cap j ≤ 2^g*j^τ) (hp : 1000*(p*τ) ≤ r)
    (hf : 1000*(6*(s+1)+2*(s+1)*(D+1)*l) ≤ r) (j : ℕ) (hj : j < 2^p) :
    (2^l)^((s+1)*(D+1))*X^h*C.cap j*X^h ≤ 2^r := by
  have ht : h*(4*n) ≤ r := by rw [hh]; exact Nat.div_mul_le_self _ _
  have hu := (hc j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj.le τ))
  have he := Nat.pow_le_pow_left hx h
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl he) hu) he).trans ?_
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by linarith only [ht,hg,hp,hf,Nat.zero_le s,Nat.zero_le r])

theorem spans (hL : 0 < L) (i : ℕ) (hi : 2^(L*k) < i) (hh : i ≤ 2^(b*k)) :
    ∃ R ∈ Finset.Ico L b, 2^(R*k) < i ∧ i ≤ 2^(2*(R*k)) := by
  induction b with
  | zero => simp at hh; have := Nat.one_le_pow (L*k) 2 (by decide); omega
  | succ b ih =>
    by_cases ha : i ≤ 2^(b*k)
    · obtain ⟨R,hR,hl,hr⟩ := ih ha
      rw [Finset.mem_Ico] at hR
      exact ⟨R,Finset.mem_Ico.mpr (by omega),hl,hr⟩
    have hl : L ≤ b := by
      by_contra! h
      exact (not_lt.mpr (hh.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right k h)))) hi
    refine ⟨b,Finset.mem_Ico.mpr (by omega),by omega,hh.trans ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    linarith only [Nat.mul_le_mul_right k (show 1 ≤ b by omega)]

theorem sum (f : ↥(Finset.Ico L b) → ℝ)
    (hb : b ≤ k) (hk : 100*k ≤ 2^k)
    (hf : ∀ i, f i ≤ 1/(2:ℝ)^k) : ∑ i, f i ≤ 1/100 := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,Nat.card_Ico,
    ← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast (show (b-L)*100 ≤ 2^k by omega)

end BPSW.LineSpace

#check @BPSW.LineSpace.room
#check @BPSW.LineSpace.spans
#check @BPSW.LineSpace.sum
#print axioms BPSW.LineSpace.room
#print axioms BPSW.LineSpace.spans
#print axioms BPSW.LineSpace.sum
