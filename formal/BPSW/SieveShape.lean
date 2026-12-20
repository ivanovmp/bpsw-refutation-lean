import BPSW.SieveForbidden

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask
open BPSW.SieveTransition BPSW.SieveScreen BPSW.SieveActual

namespace BPSW.SieveShape

variable {P d b A z : ℕ} [NeZero P] [NeZero d] {T Q : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ}

structure Data (T Q : Finset ℕ) (P d z : ℕ) (w : ℕ → ℝ) : Prop where
  primes : Primes Q
  hp : P = 1 ∨ P.Prime
  pd : P.Coprime d
  pq : P.Coprime (modulus Q)
  dq : d.Coprime (modulus Q)
  small : SievePaid.small ∣ d
  supp : ∀ a ∈ T, w a ≠ 0 → a.Prime ∧ z < a ∧ a.Coprime P ∧ a.Coprime d ∧ a.Coprime (modulus Q)

omit [NeZero P] [NeZero d] in
theorem off (h : Data T Q P d z w) {p : ℕ} (hm : p ∈ primes d P z Q) :
    p.Coprime P ∧ p.Coprime d ∧ p.Coprime (modulus Q) ∧ 2 < p := by
  obtain ⟨_,hp,hd,hq,hp'⟩ := Finset.mem_filter.mp hm
  refine ⟨?_,hp.coprime_iff_not_dvd.mpr hd,hp.coprime_iff_not_dvd.mpr hq,?_⟩
  · rcases h.hp with he | hpr
    · rw [he]; exact Nat.coprime_one_right _
    · exact (Nat.coprime_primes hp hpr).mpr hp'
  · refine lt_of_le_of_ne hp.two_le ?_
    intro he
    exact hd (he ▸ ((by decide : 2 ∣ SievePaid.small).trans h.small))

theorem shape (h : Data T Q P d z w) (hc : Cancel C except)
    (hb : b.Coprime d) (H : Subgroup (U (modulus Q))) (x : U (modulus Q)) (A : ℕ) :
    Shape T Q (P*d^2) d P z C.card w (weight (masked C w) b d A H x)
      except (scale C d H.index) := by
  refine ⟨by unfold scale; positivity,?_,?_⟩
  · intro W hw
    have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hw).1
    have hW : Primes W := fun i hi => (Finset.mem_filter.mp (hs hi)).2.1
    have hu : P.Coprime (modulus W) :=
      Nat.coprime_prod_right_iff.mpr fun i hi => (off h (hs hi)).1.symm
    have hv : (d^2 * modulus Q).Coprime (modulus W) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi => ?_
      obtain ⟨_,hd,hq,_⟩ := off h (hs hi)
      exact ((hd.pow_right 2).mul_right hq).symm
    refine main h.primes hW (fun i hi => (off h (hs hi)).2.2.2)
      (((h.pd.pow_right 2).mul_right h.pq).mul_right hu) (h.dq.pow_left 2) hv hc ?_ hb H x A
    intro a ha hw'
    obtain ⟨hp,hl,hP,hd,hq⟩ := h.supp a ha hw'
    have hcr : a.Coprime (modulus W) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi => ?_
      have he := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hs hi)).1)
      exact (Nat.coprime_primes hp (hW i hi)).mpr (lt_of_le_of_lt he hl).ne'
    exact ⟨hp.one_lt,hP.mul_right (((hd.pow_right 2).mul_right hq).mul_right hcr)⟩
  · intro r hr
    have hrq : r ∣ modulus Q := Finset.dvd_prod_of_mem _ hr
    refine SieveForbidden.project h.primes hr ((h.pd.pow_right 2).mul_right
      (h.pq.mul_right (h.pq.of_dvd_right hrq)))
      ((h.dq.mul_right (h.dq.of_dvd_right hrq)).pow_left 2) hc ?_ hb H x A
    intro a ha hw
    obtain ⟨hp,_,hP,hd,hq⟩ := h.supp a ha hw
    exact ⟨hp.one_lt,hP.mul_right ((hd.pow_right 2).mul_right
      (hq.mul_right (hq.of_dvd_right hrq)))⟩

end BPSW.SieveShape

#check @BPSW.SieveShape.off
#check @BPSW.SieveShape.shape
#print axioms BPSW.SieveShape.off
#print axioms BPSW.SieveShape.shape
