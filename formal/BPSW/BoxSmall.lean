import BPSW.BoxSplit
import BPSW.BoxBulk
import BPSW.SievePairs
import BPSW.SieveInterval

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError BPSW.BoxPrice BPSW.SievePrimitive BPSW.SieveBands
open BPSW.BoxSplit BPSW.BoxWeight

namespace BPSW.BoxSmall

variable {V A : Finset ℕ} {i : Packet} {Q x d k : ℕ}

noncomputable def piece (i : Packet) (V : Finset ℕ) (u : ℕ) :=
  if u.Coprime (modulus V) then i.2 (u : ZMod i.1) else 0

theorem mul (i : Packet) (V : Finset ℕ) (d v : ℕ) :
    piece i V (d*v) = piece i V d * piece i V v := by
  simp only [piece,Nat.coprime_mul_iff_left,Nat.cast_mul,map_mul]
  split_ifs <;> first | rfl | simp_all

theorem piece_le (i : Packet) (V : Finset ℕ) (u : ℕ) :
    ‖piece i V u‖ ≤ 1 := by
  rw [piece]
  split
  · exact i.2.norm_le_one _
  simp

theorem periodic (hi : i ∈ allPackets Q) (hp : Primes V) (x : ℕ) :
    ‖∑ u ∈ Finset.Icc 1 x, piece i V u‖ ≤ (2:ℝ)^V.card * (2*i.1) := by
  induction V using Finset.induction_on generalizing x with
  | empty =>
    obtain ⟨⟨hl,_⟩,hh⟩ := SieveBands.mem.mp hi
    have hu : i ∈ packets Q i.1 (fun _ => False) :=
      SieveBands.mem.mpr ⟨⟨hl,le_rfl⟩,hh⟩
    have he : Finset.Icc 1 x = Finset.Ioc 0 x := by ext; rw [Finset.mem_Icc,Finset.mem_Ioc]; omega
    simpa [piece,modulus,he] using SieveInterval.shift (fun n => i.2 (n : ZMod i.1))
      (SievePairs.single hu) (Nat.zero_le x)
  | @insert p V hn ih =>
    have hv : Primes V := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have h := hp p (Finset.mem_insert_self _ _)
    have ha (u : ℕ) : piece i (insert p V) u =
        piece i V u - (if p ∣ u then piece i V u else 0) := by
      have hm : modulus (insert p V) = p * modulus V := Finset.prod_insert hn
      simp only [piece,hm,Nat.coprime_mul_iff_right,
        show u.Coprime p ↔ ¬p ∣ u from Nat.coprime_comm.trans h.coprime_iff_not_dvd]
      by_cases hh : p ∣ u <;> simp [hh]
    simp_rw [ha]
    rw [Finset.sum_sub_distrib,← Finset.sum_filter,BoxBulk.multiples h.pos]
    simp_rw [mul i V p]
    rw [← Finset.mul_sum,Finset.card_insert_of_notMem hn,pow_succ',mul_assoc,two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (ih hv x) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (piece_le i V p)).trans (ih hv _)

theorem row (hi : i ∈ allPackets Q) (hp : Primes V) (hd : 0 < d) (x : ℕ) :
    ‖∑ u ∈ Finset.Icc 1 x with d ∣ u, piece i V u‖ ≤ (2:ℝ)^V.card * (2*i.1) := by
  rw [BoxBulk.multiples hd]
  simp_rw [mul i V d]
  rw [← Finset.mul_sum,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (piece_le i V d)).trans (periodic hi hp _)

theorem identity (i : Packet) (V A : Finset ℕ) (x k : ℕ) :
    SievePrimitive.sum ((Finset.Icc 1 x).filter fun u => u.Coprime (modulus V))
      (BoxWeight.weight A k) i =
        ∑ a : Slots A k, ∑ u ∈ Finset.Icc 1 x with base a ∣ u, piece i V u := by
  simp only [SievePrimitive.sum,Finset.sum_filter,formula,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u.Coprime (modulus V)
  · rw [if_pos hu]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [piece,if_pos hu]
    split <;> simp
  rw [if_neg hu]
  exact (Finset.sum_eq_zero fun _ _ => by rw [piece,if_neg hu]; simp).symm

theorem bound (hi : i ∈ allPackets Q) (hp : Primes V) (ha : Primes A)
    {D : ℕ} (hD : ∀ a : Slots A k, base a ≤ D) (x : ℕ) :
    BoxSplit.norm (Finset.Icc 1 x) (BoxWeight.weight A k) (modulus V) i ≤
      (2:ℝ)^V.card * (2*i.1) * (D * mass A k) := by
  rw [BoxSplit.norm,identity,mass,Finset.mul_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hd : 0 < base a := Finset.prod_pos fun j _ => (ha _ (a j).property).pos
  refine (row hi hp hd x).trans (le_mul_of_one_le_right (by positivity) ?_)
  rw [← mul_div_assoc,mul_one,one_le_div (Nat.cast_pos.mpr hd)]
  exact_mod_cast hD a

end BPSW.BoxSmall

#check @BPSW.BoxSmall.mul
#check @BPSW.BoxSmall.piece_le
#check @BPSW.BoxSmall.periodic
#check @BPSW.BoxSmall.row
#check @BPSW.BoxSmall.identity
#check @BPSW.BoxSmall.bound
#print axioms BPSW.BoxSmall.mul
#print axioms BPSW.BoxSmall.piece_le
#print axioms BPSW.BoxSmall.periodic
#print axioms BPSW.BoxSmall.row
#print axioms BPSW.BoxSmall.identity
#print axioms BPSW.BoxSmall.bound
