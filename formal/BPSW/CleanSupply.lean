import BPSW.CleanPrice

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.PrimeCharge BPSW.PrimeInput BPSW.PoolCarrier BPSW.CleanPrice
open BPSW.MasterCrt BPSW.NegFifteenFullNeighbours

namespace BPSW.CleanSupply

structure Raw (X T Z B H : ℕ) where
  I : Finset ℕ
  prime : Primes I
  signs : ∀ i ∈ I, 13 < i ∧ Residues i
  interval : ∀ i ∈ I, i+1 ≤ X ∧ X < 4*i
  ht : 3 ≤ T
  hz : T ≤ Z
  hx : Z ≤ X
  smooth : ∀ i ∈ I, ∀ r : ℕ, r.Prime → r ∣ i-1 → r ≤ T
  single : ∀ i ∈ I, modulus (medium T Z i) ≤ B * T^(medium T Z i).card
  joint : ∀ i ∈ I, modulus (medium T Z i) * modulus (large Z X i) ≤ H*T^(medium T Z i).card

variable {X T Z B H P D m k : ℕ} {Y : ℝ} (u : Raw X T Z B H)

noncomputable def feeAll (X D Z m : ℕ) (Y : ℝ) :=
  2*(fee X Y / D) + 4*(X:ℝ)/Z + 2*X*((1+Real.log X)/m)

noncomputable def reject (u : Raw X T Z B H) (P m : ℕ) :=
  avoid u.I P ∪ SieveSquares.bad u.I Z ∪ lowBad u.I Z m

noncomputable def keep (u : Raw X T Z B H) (P m : ℕ) := u.I \ reject u P m

theorem loss (hm : 0 < m) (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z)
    (hd : 0 < D) (hp : P = 1 ∨ P.Prime ∧ D < P) :
    (u.I.card:ℝ) ≤ (keep u P m).card + feeAll X D Z m Y := by
  have hh (i) (hi : i ∈ u.I) : 1 < i ∧ i+1 ≤ X :=
    ⟨(u.prime i hi).one_lt,(u.interval i hi).1⟩
  have hz := u.ht.trans u.hz
  have hX := hz.trans u.hx
  have hs := SieveSquares.bound u.I Z (X-1) (by omega)
    (fun i hi => ⟨(hh i hi).1,by have := (hh i hi).2; omega⟩)
  rw [Nat.cast_sub (by omega : 1 ≤ X),Nat.cast_one,sub_add_cancel] at hs
  have hu (A B : Finset ℕ) : ((A ∪ B).card:ℝ) ≤ A.card + (B.card:ℝ) := by
    exact_mod_cast Finset.card_union_le A B
  have he : u.I ⊆ keep u P m ∪ reject u P m := by
    intro i hi
    by_cases h : i ∈ reject u P m
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  refine (Nat.cast_le.mpr (Finset.card_le_card he)).trans ((hu _ _).trans
    (add_le_add le_rfl ?_))
  unfold reject feeAll
  exact (hu _ _).trans (add_le_add ((hu _ _).trans
    ((add_le_add (price hh u.prime (by omega) hy hx hd hp) hs).trans_eq (by ring)))
      (low_price hh u.hx hm))

theorem conditions {i : ℕ} (hi : i ∈ keep u P (2^k)) :
    (¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1) ∧
    (∀ r : ℕ, r.Prime → Z < r → ¬r^2 ∣ i+1) ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ Z → (r ∣ i-1 ∨ r ∣ i+1) →
      2^(r-1).factorization 2 ∣ 2^k := by
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  simp only [reject,Finset.mem_union,not_or] at hn
  refine ⟨?_,?_,?_⟩
  · by_cases hp : P = 1
    · exact .inr hp
    left
    have hh := hn.1.1
    rw [avoid,if_neg hp,either,Finset.mem_filter] at hh
    exact not_or.mp fun e => hh ⟨hi,e⟩
  · intro r hr hz hd
    apply hn.1.2
    refine Finset.mem_filter.mpr ⟨hi,r,hr,hz,?_⟩
    have hl := (u.prime i hi).pos
    have he : i^2-1 = (i-1)*(i+1) := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
      have h : (l+1)^2 = l*(l+1+1)+1 := by ring
      rw [h,Nat.add_sub_cancel]
    rw [he]
    exact dvd_mul_of_dvd_right hd _
  intro r hr ho hz hh
  apply pow_dvd_pow
  by_contra! h
  have hd : 2^k ∣ r-1 := (pow_dvd_pow 2 h.le).trans (Nat.ordProj_dvd (r-1) 2)
  exact hn.2 (Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr
    ⟨mem_low.mpr ⟨hr,by have := hr.two_le; omega,hz⟩,hd⟩,Finset.mem_filter.mpr ⟨hi,hh⟩⟩)

theorem supply (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z)
    (hd : 0 < D) (hp : P = 1 ∨ P.Prime ∧ D < P)
    (hc : feeAll X D Z (2^k) Y < u.I.card) :
    ∃ v : Supply X T Z X, (u.I.card:ℝ) ≤ v.I.card + feeAll X D Z (2^k) Y ∧
      PrimeProduct.Window v B H ∧ CutoffPaid.lowOrder v (2^k) ∧
      ∀ i ∈ v.I, ¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1 := by
  have hh := loss u (by positivity : 0 < (2:ℕ)^k) hy hx hd hp
  have he : (keep u P (2^k)).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (by linarith only [hh,hc] :
      (0:ℝ) < (keep u P (2^k)).card))
  have hs : keep u P (2^k) ⊆ u.I := Finset.sdiff_subset
  let v : Supply X T Z X :=
    ⟨_,he,fun _ hi => u.prime _ (hs hi),fun _ hi => u.signs _ (hs hi),
      fun _ hi => u.interval _ (hs hi),u.ht,u.hz,fun _ hi => u.smooth _ (hs hi),
      fun i hi _ _ h _ => (Nat.le_of_dvd (Nat.succ_pos i) h).trans (u.interval _ (hs hi)).1,
      fun _ hi => (conditions u hi).2.1⟩
  exact ⟨v,hh,⟨fun _ hi => u.single _ (hs hi),fun _ hi => u.joint _ (hs hi)⟩,
    fun _ hi => (conditions u hi).2.2,fun _ hi => (conditions u hi).1⟩

end BPSW.CleanSupply

#check @BPSW.CleanSupply.loss
#check @BPSW.CleanSupply.conditions
#check @BPSW.CleanSupply.supply
#print axioms BPSW.CleanSupply.loss
#print axioms BPSW.CleanSupply.conditions
#print axioms BPSW.CleanSupply.supply
