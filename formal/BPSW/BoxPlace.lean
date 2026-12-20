import BPSW.BoxDyadic

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxRange BPSW.BoxEstimate BPSW.BoxDyadic

namespace BPSW.BoxPlace

variable {s d m K H : ℕ}

def data (p : Parameters s d) (hm : 0 < m) (hk : X s m+1 ≤ H * T s m^K) :
    Data (X s m) (T s m) (Y s d m) (Z s d m) (z s m) (B s m) H K := by
  have hs := (widths p hm).1
  have ht := (widths p hm).2.1
  have hb := (widths p hm).2.2.1
  have hx := (widths p hm).2.2.2.1
  have hc := (widths p hm).2.2.2.2.1
  have hr := (widths p hm).2.2.2.2.2.2.2.2.1
  have hl := (widths p hm).2.2.2.2.2.2.2.2.2
  have hy := (scale p hm).1
  have hz := (scale p hm).2.1
  have hz' := (scale p hm).2.2.1
  have hsmall := (scale p hm).2.2.2.1
  have hroom : 2^5 ≤ X s m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  refine {
    A := choices s m
    k := 2*s
    C := 4*s
    L := 2^left s m
    hp := fun _ h => (Finset.mem_filter.mp h).2
    lo := fun _ h => (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1.le
    hi := fun _ h => (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2.trans
      (Nat.pow_le_pow_right (by decide) hr)
    hl := one_lt_pow₀ (by decide) (by omega)
    cap := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) hc
    hc := by omega
    hx := by rw [T,← pow_mul,← pow_add]; exact Nat.pow_le_pow_right (by decide) hx
    ht := le_trans (by decide : 3 ≤ 2^24) (Nat.pow_le_pow_right (by decide) ht)
    hy := Nat.pow_le_pow_right (by decide) hy
    hz := Nat.pow_le_pow_right (by decide) hz
    hs := Nat.pow_le_pow_right (by decide) hz'
    hb := one_lt_pow₀ (by decide) (by omega)
    hk := hk
    room := by omega
    small := ?_ }
  rw [Nat.le_div_iff_mul_le (by decide),z,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hsmall

theorem ready (p : Parameters s d) (hm : 0 < m) (hk : X s m+1 ≤ H * T s m^K)
    (hu : 6*(2*s) ≤ 2^m) :
    Scale (data p hm hk) (D s m) ((bits s m+1)^9) (bits s m) (Q s m) := by
  obtain ⟨_,_,_,_,_,hc,_,_,_,hl⟩ := widths p hm
  obtain ⟨_,_,_,_,he,_⟩ := scale p hm
  have hc' : Q s m ^ 4 < (2^left s m)^s := by
    rw [Q,← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) hc
  refine ⟨hu.trans (Nat.pow_le_pow_right (by decide) hl),?_,⟨s,s,by change 2*s = _; ring,
    hc',hc'⟩,by positivity,le_rfl,?_⟩
  · intro a
    change (∏ i : Fin (2*s), (a i).val) ≤ 2^(right s m * (2*s))
    rw [pow_mul]
    have hi (i : Fin (2*s)) : (a i).val ≤ 2^right s m :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (a i).property).1).2
    simpa using! (Finset.prod_le_prod' (s := Finset.univ) (f := fun i => (a i).val)
      (g := fun _ => 2^right s m) (fun i _ => hi i))
  rw [Z,z,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

end BPSW.BoxPlace

#check @BPSW.BoxPlace.data
#check @BPSW.BoxPlace.ready
#print axioms BPSW.BoxPlace.data
#print axioms BPSW.BoxPlace.ready
