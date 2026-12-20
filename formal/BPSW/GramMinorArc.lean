import BPSW.ArcNodes
import BPSW.GramShortReturn
import Mathlib.Data.Nat.Factorial.Basic

set_option Elab.async false

namespace BPSW.GramMinorArc

/-- Reduction modulo the least short denominator already has a coprime numerator. -/
theorem center_coprime {ξ a : ℤ} {G F d : ℕ} (hd : 0 < d)
    (ha : (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G)
    (hmin : ∀ n : ℕ, 0 < n → n < d → ∀ b : ℤ, (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-b*G|) :
    ((a % (d:ℤ)).toNat).Coprime d := by
  let c := (a % (d:ℤ)).toNat
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hc : (c:ℤ) = a % (d:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  by_contra hn
  let g := c.gcd d
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hg : 1 < g := by
    have hne : g ≠ 1 := hn
    omega
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hgc : g ∣ c := Nat.gcd_dvd_left _ _
  have hga : (g:ℤ) ∣ a := by
    rw [← Int.emod_add_ediv_mul a (d:ℤ), ← hc]
    exact dvd_add (by exact_mod_cast hgc) (dvd_mul_of_dvd_right (by exact_mod_cast hgd) _)
  obtain ⟨b, hb⟩ := hga
  let n := d/g
  have hn₀ : 0 < n := Nat.div_pos (Nat.le_of_dvd hd hgd) hgpos
  have hnd : n < d := Nat.div_lt_self hd hg
  have hgn : (g:ℤ)*(n:ℤ) = d := by exact_mod_cast Nat.mul_div_cancel' hgd
  have hs : (g:ℤ)*((n:ℤ)*ξ-b*G) = (d:ℤ)*ξ-a*G := by
    rw [hb, ← hgn]
    ring
  have hgn₀ : (0:ℤ) ≤ g := Nat.cast_nonneg _
  have hgn₁ : (1:ℤ) ≤ g := by exact_mod_cast hgpos
  let A := (F:ℤ)*|(n:ℤ)*ξ-b*G|
  have hnA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hAG : A ≤ (G:ℤ) := calc
    _ ≤ (g:ℤ)*A := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hgn₁ hnA
    _ = (F:ℤ)*|(g:ℤ)*((n:ℤ)*ξ-b*G)| := by
      rw [abs_mul, abs_of_nonneg hgn₀]
      unfold A
      ring
    _ ≤ _ := by rwa [hs]
  exact (not_le_of_gt (hmin n hn₀ hnd b)) hAG

/-- A short return with a reduced denominator dividing the modulus
gives an actual node of the finite major-arc mask. -/
theorem small_return_mem {G Q Y d : ℕ} (hG : 0 < G) (hQ : 0 < Q) (hQY : Q ≤ Y)
    (hd : 0 < d) (hdQ : d ≤ Q) (hdG : d ∣ G) (ξ : ZMod G) (a : ℤ)
    (ha : (↑(Y/Q:ℕ):ℤ)*|(d:ℤ)*(ξ.val:ℤ)-a*G| ≤ G)
    (hcop : ((a % (d:ℤ)).toNat).Coprime d) :
    ξ ∈ ArcNodes.major Q Q Y G := by
  letI : NeZero G := ⟨hG.ne'⟩
  let F := Y/Q
  let c := (a % (d:ℤ)).toNat
  let r := (ξ.val:ℤ)-a*(↑(G/d:ℕ):ℤ)
  have hF : 0 < F := Nat.div_pos hQY hQ
  have hY : 0 < Y := hQ.trans_le hQY
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hc : (c:ℤ) = a % (d:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  have hcd : c < d := by
    have h := Int.emod_lt_of_pos a hd'
    rw [← hc] at h
    exact_mod_cast h
  have hdiv : (d:ℤ)*(↑(G/d:ℕ):ℤ) = G := by exact_mod_cast Nat.mul_div_cancel' hdG
  have hYF : Y ≤ 2*Q*F := calc
    _ = Y%Q + Q*F := (Nat.mod_add_div _ _).symm
    _ ≤ Q*F + Q*F := Nat.add_le_add_right
      ((Nat.mod_lt _ hQ).le.trans (Nat.le_mul_of_pos_right _ hF)) _
    _ = _ := by ring
  have hr : (d:ℤ)*r = (d:ℤ)*(ξ.val:ℤ)-a*G := by
    unfold r
    linear_combination -a*hdiv
  have hF' : 0 ≤ (F:ℤ) := Nat.cast_nonneg _
  have hFd : (F:ℤ)*|r| ≤ (G:ℤ) := calc
    _ ≤ (F:ℤ)*((d:ℤ)*|r|) := by
      apply mul_le_mul_of_nonneg_left _ hF'
      have h : (1:ℤ) ≤ d := by exact_mod_cast hd
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg r)
    _ = (F:ℤ)*|(d:ℤ)*r| := by rw [abs_mul, abs_of_nonneg hd'.le]
    _ ≤ _ := by rwa [hr]
  have hrY : |r| * (Y:ℤ) ≤ 2*(G:ℤ)*Q := calc
    _ ≤ |r| * (2*(Q:ℤ)*F) := mul_le_mul_of_nonneg_left (by exact_mod_cast hYF) (abs_nonneg r)
    _ = (2*(Q:ℤ))*((F:ℤ)*|r|) := by ring
    _ ≤ (2*(Q:ℤ))*(G:ℤ) := mul_le_mul_of_nonneg_left hFd (mul_nonneg (by decide) (Nat.cast_nonneg _))
    _ = _ := by ring
  have hrNat : r.natAbs*Y ≤ 2*G*Q := by
    have h : (r.natAbs:ℤ)*(Y:ℤ) ≤ 2*(G:ℤ)*Q := by rwa [Int.natCast_natAbs]
    exact_mod_cast h
  have hrWidth : |r| ≤ (ArcNodes.width G Q Y:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le hY).mpr hrNat
  have hcq : (c:ℤ)+a/(d:ℤ)*(d:ℤ) = a := by
    rw [hc]
    exact Int.emod_add_ediv_mul _ _
  have hcZ : (↑(G/d*c:ℕ):ℤ) + (a/(d:ℤ))*(G:ℤ) = a*(↑(G/d:ℕ):ℤ) := by
    rw [Nat.cast_mul]
    linear_combination (↑(G/d:ℕ):ℤ)*hcq - (a/(d:ℤ))*hdiv
  have hcG : (↑(G/d*c:ℕ):ZMod G) = (a:ZMod G)*(↑(G/d:ℕ):ZMod G) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
      using congrArg (fun z : ℤ => (z:ZMod G)) hcZ
  refine ArcNodes.mem_major.mpr ⟨d,c,r,hd,hdQ,hcd,hcop,hrWidth,?_⟩
  have hrG : (r:ZMod G) = ξ - (a:ZMod G)*(↑(G/d:ℕ):ZMod G) := by
    simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcG, hrG]
  ring

theorem bound {G Q Y : ℕ} (hQ : 0 < Q) (hQY : Q ≤ Y) (hG : 0 < G)
    (hfac : Q.factorial ∣ G) (ξ : ZMod G) (hξ : ξ ∉ ArcNodes.major Q Q Y G) :
    ∃ d : ℕ, Q < d ∧ d ≤ Y/Q ∧ ∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (d:ℤ) →
      (G:ℤ) ≤ 2*(d:ℤ)*|h*(ξ.val:ℤ)-k*G| := by
  obtain ⟨d, hd, hdF, ⟨a, ha⟩, hmin, hsep⟩ :=
    GramShortReturn.exists_min (ξ.val:ℤ) hG (Nat.div_pos hQY hQ)
  refine ⟨d, ?_, hdF, hsep⟩
  by_contra! hdQ
  exact hξ (small_return_mem hG hQ hQY hd hdQ ((Nat.dvd_factorial hd hdQ).trans hfac)
    ξ a ha (center_coprime hd ha hmin))

end BPSW.GramMinorArc

#check @BPSW.GramMinorArc.center_coprime
#print axioms BPSW.GramMinorArc.center_coprime
#check @BPSW.GramMinorArc.small_return_mem
#print axioms BPSW.GramMinorArc.small_return_mem
#check @BPSW.GramMinorArc.bound
#print axioms BPSW.GramMinorArc.bound
