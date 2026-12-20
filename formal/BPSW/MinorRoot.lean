import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.MinorRoot

abbrev Root := ℕ × ℕ × ℕ

def roots (U V : ℕ) : Finset Root :=
  (Finset.Icc U (16*U) ×ˢ (Finset.Ioc V (2*V) ×ˢ Finset.Icc 1 (2*V))).filter fun g =>
    g.2.2 < g.2.1 ∧ g.1*g.2.2 ≡ 1 [MOD g.2.1]

def c (g : Root) : ℤ := ↑((g.1*g.2.2-1)/g.2.1 : ℕ)

private theorem mem_roots {U V : ℕ} {g : Root} : g ∈ roots U V ↔
    U ≤ g.1 ∧ g.1 ≤ 16*U ∧ V < g.2.1 ∧ g.2.1 ≤ 2*V ∧
      1 ≤ g.2.2 ∧ g.2.2 ≤ 2*V ∧ g.2.2 < g.2.1 ∧ g.1*g.2.2 ≡ 1 [MOD g.2.1] := by
  simp only [roots, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc, and_assoc]

theorem det {U V : ℕ} {g : Root} (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) :
    (g.1 : ℤ)*g.2.2 - (g.2.1 : ℤ)*c g = 1 := by
  obtain ⟨hu, _, hs, _, hd, _, _, hm⟩ := mem_roots.mp hg
  have hp : 1 ≤ g.1*g.2.2 := Nat.mul_pos (hU.trans_le hu) hd
  obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' hp).mp hm.symm
  have hc : c g = (r : ℤ) := by
    unfold c
    rw [hr, Nat.mul_div_cancel_left _ (hV.trans hs)]
  have he : g.1*g.2.2 = g.2.1*r+1 := by omega
  have he' : (g.1 : ℤ)*g.2.2 = (g.2.1 : ℤ)*r+1 := by exact_mod_cast he
  rw [hc]
  omega

theorem coprime {U V : ℕ} {g : Root} (hg : g ∈ roots U V) : g.1.Coprime g.2.1 := by
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := mem_roots.mp hg
  exact Nat.coprime_of_mul_modEq_one _ hm

theorem exists_unique {U V u s : ℕ} (_hU : 0 < U) (hV : 0 < V)
    (hu : U ≤ u) (hu' : u ≤ 16*U) (hs : V < s) (hs' : s ≤ 2*V) (hc : u.Coprime s) :
    ∃! d : ℕ, (u,s,d) ∈ roots U V := by
  have hs₁ : 1 < s := (show 1 ≤ V from hV).trans_lt hs
  letI : NeZero s := ⟨by omega⟩
  let d := ((u : ZMod s)⁻¹).val
  have hds : d < s := ZMod.val_lt _
  have hmod : u*d ≡ 1 [MOD s] := by
    apply (ZMod.natCast_eq_natCast_iff (u*d) 1 s).mp
    rw [Nat.cast_mul, Nat.cast_one]
    dsimp only [d]
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one u hc
  have hd : 1 ≤ d := by
    by_contra hn
    have hd0 : d = 0 := by omega
    have hm : (u*d)%s = 1%s := hmod
    simp [hd0, Nat.mod_eq_of_lt hs₁] at hm
  refine ⟨d, mem_roots.mpr ⟨hu, hu', hs, hs', hd, hds.le.trans hs', hds, hmod⟩, ?_⟩
  intro t ht
  obtain ⟨_, _, _, _, _, _, hts, htm⟩ := mem_roots.mp ht
  have he : t%s = d%s := Nat.ModEq.cancel_left_of_coprime hc.symm (htm.trans hmod.symm)
  simpa only [Nat.mod_eq_of_lt hts, Nat.mod_eq_of_lt hds] using he

end BPSW.MinorRoot

#check @BPSW.MinorRoot.roots
#check @BPSW.MinorRoot.c
#check @BPSW.MinorRoot.det
#check @BPSW.MinorRoot.coprime
#check @BPSW.MinorRoot.exists_unique
#print axioms BPSW.MinorRoot.det
#print axioms BPSW.MinorRoot.coprime
#print axioms BPSW.MinorRoot.exists_unique
