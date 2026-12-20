import BPSW.ArcNodes
import Mathlib.Data.Nat.Factorial.Basic

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.ArcLift

def addr (G : ℕ) (z : (ℕ × ℕ) × ℤ) : ZMod G :=
  (↑(G/z.1.1*z.1.2:ℕ) : ZMod G) + (z.2 : ZMod G)

private theorem center_mul {G q c : ℕ} (hqG : q ∣ G) :
    (↑(G/q*c:ℕ) : ZMod G) * (q:ZMod G) = 0 := by
  have he : (G/q*c)*q = G*c := calc
    _ = (G/q*q)*c := by ring
    _ = _ := by rw [Nat.div_mul_cancel hqG]
  rw [← Nat.cast_mul, he, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem width_small {G Q Z Y q q' : ℕ} (hG : 0 < G)
    (hcut : 4*Q^2*Z < Y) (hq : q ≤ Q) (hq' : q' ≤ Q) :
    2*ArcNodes.width G Z Y*(q*q') < G := by
  let R := ArcNodes.width G Z Y
  have hR : R*Y ≤ 2*G*Z := Nat.div_mul_le_self _ _
  have hqq' : q*q' ≤ Q*Q := Nat.mul_le_mul hq hq'
  have he : (2*R*(q*q'))*Y < G*Y := calc
    _ = (2*(R*Y))*(q*q') := by ring
    _ ≤ (2*(2*G*Z))*(q*q') := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hR)
    _ ≤ (2*(2*G*Z))*(Q*Q) := Nat.mul_le_mul_left _ hqq'
    _ = G*(4*Q^2*Z) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hcut hG
  by_contra hn
  exact (not_le_of_gt he) (Nat.mul_le_mul_right Y (le_of_not_gt hn))

private theorem zero_of_small_multiple {G : ℕ} {u : ℤ}
    (hu : |u| < (G:ℤ)) (hd : (u : ZMod G) = 0) : u = 0 := by
  by_contra hn
  have hD := (ZMod.intCast_zmod_eq_zero_iff_dvd u G).mp hd
  have hNat := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hD)
  have hlo : (G:ℤ) ≤ |u| := by simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hNat
  exact (not_le_of_gt hu) hlo

theorem coordinates {G Q Z Y q q' c c' : ℕ} {r r' : ℤ}
    (hG : 0 < G) (hfac : Q.factorial ∣ G) (hcut : 4*Q^2*Z < Y)
    (hq0 : 1 ≤ q) (hqQ : q ≤ Q) (hcq : c < q) (hred : c.Coprime q)
    (hq0' : 1 ≤ q') (hqQ' : q' ≤ Q) (hcq' : c' < q') (hred' : c'.Coprime q')
    (hr : |r| ≤ (ArcNodes.width G Z Y:ℤ)) (hr' : |r'| ≤ (ArcNodes.width G Z Y:ℤ))
    (he : addr G ((q,c),r) = addr G ((q',c'),r')) :
    q = q' ∧ c = c' ∧ r = r' := by
  letI : NeZero G := ⟨hG.ne'⟩
  let R := ArcNodes.width G Z Y
  have hqG := (Nat.dvd_factorial hq0 hqQ).trans hfac
  have hqG' := (Nat.dvd_factorial hq0' hqQ').trans hfac
  change (↑(G/q*c:ℕ) : ZMod G) + (r : ZMod G) =
    (↑(G/q'*c':ℕ) : ZMod G) + (r' : ZMod G) at he
  have hL : (↑(G/q*c:ℕ) : ZMod G) * ((q:ZMod G)*(q':ZMod G)) = 0 := by
    rw [← mul_assoc, center_mul hqG, zero_mul]
  have hR : (↑(G/q'*c':ℕ) : ZMod G) * ((q:ZMod G)*(q':ZMod G)) = 0 := by
    rw [mul_comm (q:ZMod G) (q':ZMod G), ← mul_assoc, center_mul hqG', zero_mul]
  have hmul := congrArg (fun x : ZMod G => x*((q:ZMod G)*(q':ZMod G))) he
  simp only [add_mul, hL, hR, zero_add] at hmul
  have hz : ((↑((r-r')*((q:ℤ)*(q':ℤ))) : ZMod G)) = 0 := by
    push_cast
    rw [sub_mul, sub_eq_zero]
    exact hmul
  have hqq' : 0 ≤ (q:ℤ)*(q':ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hrDiff : |r-r'| ≤ 2*(R:ℤ) := by
    rw [abs_le] at hr hr' ⊢
    change -(R:ℤ) ≤ r ∧ r ≤ (R:ℤ) at hr
    change -(R:ℤ) ≤ r' ∧ r' ≤ (R:ℤ) at hr'
    omega
  have hsmall : |(r-r')*((q:ℤ)*(q':ℤ))| < (G:ℤ) := calc
    _ = |r-r'| * ((q:ℤ)*(q':ℤ)) := by rw [abs_mul, abs_of_nonneg hqq']
    _ ≤ 2*(R:ℤ)*((q:ℤ)*(q':ℤ)) := mul_le_mul_of_nonneg_right hrDiff hqq'
    _ < _ := by exact_mod_cast width_small hG hcut hqQ hqQ'
  have hqq0 : (q:ℤ)*(q':ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show q ≠ 0 by omega)) (by exact_mod_cast (show q' ≠ 0 by omega))
  have hre : r = r' := sub_eq_zero.mp
    ((mul_eq_zero.mp (zero_of_small_multiple hsmall hz)).resolve_right hqq0)
  have hce : (↑(G/q*c:ℕ) : ZMod G) = (↑(G/q'*c':ℕ) : ZMod G) :=
    add_right_cancel (by simpa only [hre] using he)
  have hlt : G/q*c < G := calc
    _ < G/q*q := Nat.mul_lt_mul_of_pos_left hcq (Nat.div_pos (Nat.le_of_dvd hG hqG) hq0)
    _ = _ := Nat.div_mul_cancel hqG
  have hlt' : G/q'*c' < G := calc
    _ < G/q'*q' := Nat.mul_lt_mul_of_pos_left hcq' (Nat.div_pos (Nat.le_of_dvd hG hqG') hq0')
    _ = _ := Nat.div_mul_cancel hqG'
  have hNat : G/q*c = G/q'*c' := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] using congrArg ZMod.val hce
  have hcross : c*q' = c'*q := by
    apply Nat.eq_of_mul_eq_mul_left hG
    calc
      _ = (G/q*q)*(c*q') := by rw [Nat.div_mul_cancel hqG]
      _ = (G/q*c)*(q*q') := by ring
      _ = (G/q'*c')*(q*q') := congrArg (fun x => x*(q*q')) hNat
      _ = (G/q'*q')*(c'*q) := by ring
      _ = _ := by rw [Nat.div_mul_cancel hqG']
  have hqd : q ∣ q' := hred.symm.dvd_of_dvd_mul_left (by rw [hcross]; exact dvd_mul_left _ _)
  have hqd' : q' ∣ q := hred'.symm.dvd_of_dvd_mul_left (by rw [← hcross]; exact dvd_mul_left _ _)
  have hqe : q = q' := Nat.dvd_antisymm hqd hqd'
  refine ⟨hqe, Nat.eq_of_mul_eq_mul_right hq0 ?_, hre⟩
  simpa only [← hqe] using hcross

theorem injOn {G Q Z Y : ℕ} (hG : 0 < G) (hfac : Q.factorial ∣ G)
    (hcut : 4*Q^2*Z < Y) :
    Set.InjOn (addr G)
      (↑(ArcNodes.centers Q ×ˢ ArcNodes.offsets (ArcNodes.width G Z Y)) : Set ((ℕ × ℕ) × ℤ)) := by
  rintro ⟨⟨q,c⟩,r⟩ hx ⟨⟨q',c'⟩,r'⟩ hy he
  obtain ⟨hqc, hr⟩ := Finset.mem_product.mp hx
  obtain ⟨hqc', hr'⟩ := Finset.mem_product.mp hy
  obtain ⟨hQ, hlt, hcop⟩ := Finset.mem_filter.mp hqc
  obtain ⟨hQ', hlt', hcop'⟩ := Finset.mem_filter.mp hqc'
  obtain ⟨hq0,hqQ⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hQ).1
  obtain ⟨hq0',hqQ'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hQ').1
  obtain ⟨rfl,rfl,rfl⟩ := coordinates hG hfac hcut hq0 hqQ hlt hcop hq0' hqQ' hlt' hcop'
    (abs_le.mpr (Finset.mem_Icc.mp hr)) (abs_le.mpr (Finset.mem_Icc.mp hr')) he
  rfl

end BPSW.ArcLift

#check @BPSW.ArcLift.coordinates
#check @BPSW.ArcLift.injOn
#print axioms BPSW.ArcLift.coordinates
#print axioms BPSW.ArcLift.injOn
