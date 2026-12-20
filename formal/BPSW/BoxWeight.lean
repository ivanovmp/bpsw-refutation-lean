import BPSW.ScoreCertificate

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.BoxWeight

abbrev Slots (A : Finset ℕ) (k : ℕ) := Fin k → ↥A
def base {A : Finset ℕ} {k : ℕ} (a : Slots A k) : ℕ := ∏ i, (a i).val
def reps (A : Finset ℕ) (k u : ℕ) := Finset.univ.filter fun a : Slots A k => base a ∣ u
noncomputable def weight (A : Finset ℕ) (k u : ℕ) := ((reps A k u).card:ℝ)
noncomputable def mass (A : Finset ℕ) (k : ℕ) := ∑ a : Slots A k, 1/(base a:ℝ)

variable {A : Finset ℕ} {k T x L u C : ℕ}

theorem formula (A : Finset ℕ) (k u : ℕ) :
    weight A k u = ∑ a : Slots A k, if base a ∣ u then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem power (A : Finset ℕ) (k : ℕ) :
    mass A k = (∑ p ∈ A, 1/(p:ℝ))^k := by
  have he := Fintype.prod_sum (fun (_ : Fin k) (p : ↥A) => 1/(p.val:ℝ))
  have hs : (∑ p : ↥A, 1/(p.val:ℝ)) = ∑ p ∈ A, 1/(p:ℝ) :=
    Finset.sum_attach A (fun p => 1/(p:ℝ))
  simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  rw [he,mass]
  exact Finset.sum_congr rfl fun a _ => by simp [base]

theorem support (hp : Primes A) (hl : ∀ q ∈ A, L ≤ q) (ht : ∀ q ∈ A, q ≤ T)
    (hx : x ≤ L^k*T) (hu : 1 ≤ u) (hu' : u ≤ x) (hw : 0 < weight A k u)
    (r : ℕ) (hr : r.Prime) (hd : r ∣ u) : r ≤ T := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hw)
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp ha).2
  rw [hv] at hd
  rcases hr.dvd_mul.mp hd with h|h
  · obtain ⟨i,_,hi⟩ := (hr.prime.dvd_finsetProd_iff (fun i => (a i).val)).mp h
    exact (Nat.le_of_dvd (hp _ (a i).property).pos hi).trans (ht _ (a i).property)
  have he : L^k ≤ base a := by
    simpa [base] using (Finset.prod_le_prod' (s := Finset.univ) (f := fun _ : Fin k => L)
      (g := fun i => (a i).val) fun i _ => hl _ (a i).property)
  have hv' : 0 < v := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hv; omega
  have hb : 0 < base a := Finset.prod_pos fun i _ => (hp _ (a i).property).pos
  exact (Nat.le_of_dvd hv' h).trans (Nat.le_of_mul_le_mul_left
    (hv.ge.trans (hu'.trans (hx.trans (Nat.mul_le_mul_right T he)))) hb)

theorem cap (hp : Primes A) (hl : ∀ q ∈ A, L ≤ q) (hl' : 1 < L)
    (hx : x < L^(C+1)) (hu : 1 ≤ u) (hu' : u ≤ x) (k : ℕ) :
    weight A k u ≤ ((C:ℝ)^k) := by
  let V := A ∩ u.primeFactors
  have hh : V.card ≤ C := by
    have hm : L^V.card ≤ modulus V := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' fun p h => hl p (Finset.mem_inter.mp h).1
    have hd : modulus V ∣ u :=
      (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right).trans
        (Nat.prod_primeFactors_dvd u)
    by_contra! he
    exact (not_le_of_gt hx) ((Nat.pow_le_pow_right (by omega : 0 < L) he).trans
      (hm.trans ((Nat.le_of_dvd hu hd).trans hu')))
  have hi (a : ↥(reps A k u)) (i : Fin k) : (a.val i).val ∈ V := by
    have hd : base a.val ∣ u := (Finset.mem_filter.mp a.property).2
    exact Finset.mem_inter.mpr ⟨(a.val i).property,Nat.mem_primeFactors.mpr
      ⟨hp _ (a.val i).property,(Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hd,by omega⟩⟩
  let f (a : ↥(reps A k u)) : Slots V k := fun i => ⟨(a.val i).val,hi a i⟩
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun v : ↥V => v.val) (congrFun he i)))
  have hb := Fintype.card_le_of_injective f hf
  simp only [Slots,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hb
  unfold weight
  exact_mod_cast hb.trans (Nat.pow_le_pow_left hh k)

end BPSW.BoxWeight

#check @BPSW.BoxWeight.formula
#check @BPSW.BoxWeight.power
#check @BPSW.BoxWeight.support
#check @BPSW.BoxWeight.cap
#print axioms BPSW.BoxWeight.formula
#print axioms BPSW.BoxWeight.power
#print axioms BPSW.BoxWeight.support
#print axioms BPSW.BoxWeight.cap
