import BPSW.BoxRange
import BPSW.ScoreFree

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight BPSW.ScoreModel

namespace BPSW.BoxBulk

variable {S A : Finset ℕ} {u v L k x : ℕ}

theorem one (S : Finset ℕ) (u : ℕ) : 1 ≤ price S u :=
  Finset.one_le_prod fun _ _ => by unfold factor; split <;> simp; positivity

theorem submul (hp : Primes S) (u v : ℕ) :
    price S (u*v) ≤ price S u * price S v := by
  rw [price,price,price,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => by unfold factor; split <;> positivity) fun p h => ?_
  have hi (n) : 1 ≤ factor n p := by unfold factor; split <;> simp; positivity
  by_cases hd : p ∣ u*v
  · rcases (hp p h).dvd_mul.mp hd with ha|ha
    · refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right (zero_le_one.trans (hi u)) (hi v))
      simp [factor,ha,hd]
    refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left (zero_le_one.trans (hi v)) (hi u))
    simp [factor,ha,hd]
  rw [factor,if_neg hd]
  exact one_le_mul_of_one_le_of_one_le (hi u) (hi v)

theorem single (hp : Primes S) {p : ℕ} (hq : p.Prime) :
    price S p ≤ 1 + 6/(p:ℝ) := by
  by_cases h : p ∈ S
  · rw [price,Finset.prod_eq_single_of_mem p h]
    · simp [factor]
    intro q hq' hn
    simp [factor,show ¬ q ∣ p from fun hd => hn ((Nat.prime_dvd_prime_iff_eq (hp q hq') hq).mp hd)]
  have he : price S p = 1 := Finset.prod_eq_one fun q hh => if_neg
    (fun hd => h (((Nat.prime_dvd_prime_iff_eq (hp q hh) hq).mp hd) ▸ hh))
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem tuple (hp : Primes S) (ha : Primes A) (hl : ∀ q ∈ A, L ≤ q)
    (hL : 0 < L) (hk : 6*k ≤ L) (a : Slots A k) : price S (base a) ≤ Real.exp 1 := by
  let c := Real.exp (6/(L:ℝ))
  have hi (V : Finset (Fin k)) : price S (∏ i ∈ V, (a i).val) ≤ c^V.card := by
    induction V using Finset.induction_on with
    | empty =>
      have he : price S 1 = 1 :=
        Finset.prod_eq_one fun p h => if_neg (hp p h).not_dvd_one
      simp [he]
    | @insert i V hn ih =>
      rw [Finset.prod_insert hn,Finset.card_insert_of_notMem hn,pow_succ']
      refine (submul hp _ _).trans (mul_le_mul ?_ ih (zero_le_one.trans (one _ _))
        (Real.exp_pos _).le)
      refine (single hp (ha _ (a i).property)).trans ?_
      rw [add_comm]
      exact (add_le_add (div_le_div_of_nonneg_left (by norm_num)
        (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr (hl _ (a i).property))) le_rfl).trans
          (Real.add_one_le_exp _)
  refine (hi Finset.univ).trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  unfold c
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hL),
    one_mul,mul_comm]
  exact_mod_cast hk

theorem multiples {α : Type*} [AddCommMonoid α] {d : ℕ} (hd : 0 < d)
    (x : ℕ) (g : ℕ → α) :
    (∑ u ∈ Finset.Icc 1 x with d ∣ u, g u) =
      ∑ v ∈ Finset.Icc 1 (x/d), g (d*v) := by
  have he : ((Finset.Icc 1 x).filter fun u => d ∣ u) =
      (Finset.Icc 1 (x/d)).image (fun v => d*v) := by
    ext u
    rw [Finset.mem_filter,Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨⟨hl,hh⟩,⟨v,rfl⟩⟩
      refine ⟨v,Finset.mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd).mpr
        (by rwa [Nat.mul_comm])⟩,rfl⟩
      by_contra! h
      rw [show v = 0 by omega,mul_zero] at hl
      omega
    rintro ⟨v,hv,rfl⟩
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hv
    exact ⟨⟨Nat.mul_pos hd hl,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hh⟩,
      dvd_mul_right _ _⟩
  rw [he,Finset.sum_image]
  exact fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hd hh

theorem total (hp : Primes S) (ha : Primes A) (hl : ∀ q ∈ A, L ≤ q)
    (hL : 0 < L) (hk : 6*k ≤ L) (x : ℕ) :
    (∑ u ∈ Finset.Icc 1 x, weight A k u * price S u) ≤
      Real.exp 7 * x * mass A k := by
  simp only [formula,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm,mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hd : 0 < base a := Finset.prod_pos fun i _ => (ha _ (a i).property).pos
  rw [← Finset.sum_filter,multiples hd]
  refine le_trans (b := ∑ v ∈ Finset.Icc 1 (x/base a), Real.exp 1 * price S v)
    (Finset.sum_le_sum fun v _ => (submul hp _ _).trans
      (mul_le_mul_of_nonneg_right (tuple hp ha hl hL hk a) (zero_le_one.trans (one _ _)))) ?_
  rw [← Finset.mul_sum]
  have hb : (↑(x/base a : ℕ):ℝ) ≤ (x:ℝ)/(base a:ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
    exact_mod_cast Nat.div_mul_le_self x (base a)
  refine (mul_le_mul_of_nonneg_left ((ScoreFree.bound hp _).trans
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_
  rw [show (7:ℝ) = 1+6 by norm_num,Real.exp_add]
  ring

end BPSW.BoxBulk

#check @BPSW.BoxBulk.one
#check @BPSW.BoxBulk.submul
#check @BPSW.BoxBulk.single
#check @BPSW.BoxBulk.tuple
#check @BPSW.BoxBulk.multiples
#check @BPSW.BoxBulk.total
#print axioms BPSW.BoxBulk.one
#print axioms BPSW.BoxBulk.submul
#print axioms BPSW.BoxBulk.single
#print axioms BPSW.BoxBulk.tuple
#print axioms BPSW.BoxBulk.multiples
#print axioms BPSW.BoxBulk.total
