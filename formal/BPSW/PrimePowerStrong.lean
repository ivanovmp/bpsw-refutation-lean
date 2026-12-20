import BPSW.NormOneInvolution

/-!
Ordinary and strong components agree on odd prime-power moduli. The Lucas
proof uses the actual norm-one quotient and the proved local involution
theorem; it does not assume that the quadratic algebra is an integral domain.
-/

namespace BPSW

open QuadraticAlgebra

theorem power_implies_strong_of_square_dichotomy {G : Type*} [Monoid G]
    (g ε : G)
    (hdich : ∀ k : ℕ, (g ^ k) ^ 2 = 1 → g ^ k = 1 ∨ g ^ k = ε)
    (s d : ℕ) (h : g ^ (2 ^ s * d) = 1) :
    g ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ g ^ (2 ^ r * d) = ε := by
  induction s with
  | zero => exact Or.inl (by simpa only [pow_zero, one_mul] using h)
  | succ s ih =>
      have hsq : (g ^ (2 ^ s * d)) ^ 2 = 1 := by
        rw [← pow_mul, show 2 ^ s * d * 2 = 2 ^ (s + 1) * d by
          rw [pow_succ]; ring]
        exact h
      rcases hdich _ hsq with hprev | heps
      · rcases ih hprev with hbase | ⟨r, hrs, hr⟩
        · exact Or.inl hbase
        · exact Or.inr ⟨r, by omega, hr⟩
      · exact Or.inr ⟨s, by omega, heps⟩

theorem primePower_power_implies_strong {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    (x : ZMod (p ^ E)) (s d : ℕ) (h : x ^ (2 ^ s * d) = 1) :
    x ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ x ^ (2 ^ r * d) = -1 :=
  power_implies_strong_of_square_dichotomy x (-1)
    (fun k hk => (primePower_sq_eq_one_iff hp hp2 hE (x ^ k)).mp hk) s d h

theorem primePower_norm_one_power_implies_strong {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    {a b : ZMod (p ^ E)} (y : QuadraticAlgebra (ZMod (p ^ E)) a b)
    (hnorm : y.norm = 1) (s d : ℕ) (h : y ^ (2 ^ s * d) = 1) :
    y ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ y ^ (2 ^ r * d) = -1 := by
  apply power_implies_strong_of_square_dichotomy y (-1) _ s d h
  intro k hk
  apply primePower_norm_one_sq_eq_one hp hp2 hE (y ^ k) _ hk
  rw [map_pow, hnorm, one_pow]

theorem primePower_strongMR2_iff_fermat2 {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    StrongMR2 (p ^ E) ↔ Fermat2 (p ^ E) := by
  constructor
  · exact strongMR2_implies_fermat2
  · intro hF
    have hn : 1 < p ^ E := one_lt_pow₀ hp.one_lt hE.ne'
    obtain ⟨s, d, hd, hnd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p ^ E - 1 ≠ 0)
    refine ⟨s, d, hnd, hd, ?_⟩
    apply primePower_power_implies_strong hp hp2 hE (2 : ZMod (p ^ E)) s d
    change (2 : ZMod (p ^ E)) ^ (p ^ E - 1) = 1 at hF
    rwa [hnd] at hF

theorem primePower_strongLucas_iff_ordinaryLucas {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    (P Q : ZMod (p ^ E)) (hQ : IsUnit Q) :
    StrongLucas (p ^ E) P Q ↔ OrdinaryLucas (p ^ E) P Q := by
  constructor
  · exact strongLucas_implies_ordinaryLucas
  · intro hL
    let A := QuadraticAlgebra (ZMod (p ^ E)) (-Q) P
    let g : Aˣ := lucasRatio P Q hQ
    have h2 : IsUnit (2 : ZMod (p ^ E)) :=
      (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr
        ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
    have hgnorm : QuadraticAlgebra.norm (g : A) = 1 := lucasRatio_norm P Q hQ
    obtain ⟨t, e, he, hne⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p ^ E + 1 ≠ 0)
    have hgpow : g ^ (2 ^ t * e) = 1 := by
      rw [← hne]
      exact (lucasU_eq_zero_iff_ratio_pow_eq_one P Q h2 hQ _).mp hL
    have hvpow : (g : A) ^ (2 ^ t * e) = 1 := by
      have hh := congrArg (fun u : Aˣ => (u : A)) hgpow
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hh
    have hstrong := primePower_norm_one_power_implies_strong hp hp2 hE (g : A)
      hgnorm t e hvpow
    apply (strongLucas_iff_ratio_strong P Q h2 hQ).mpr
    refine ⟨t, e, hne, he, ?_⟩
    rcases hstrong with hbase | ⟨r, hrt, hr⟩
    · left
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hbase
    · right
      refine ⟨r, hrt, ?_⟩
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.coe_neg_one] using hr

/-- Equality of acceptance on odd prime powers, including all shared guards.
This is not a claim that such a composite is rejected. -/
theorem primePower_acceptsSS_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    AcceptsSS (p ^ E) ↔ AcceptsWW (p ^ E) := by
  constructor
  · exact acceptsSS_implies_WW
  · rintro (htwo | ⟨k, hg, hF, hL⟩)
    · exact Or.inl htwo
    · refine Or.inr ⟨k, hg, (primePower_strongMR2_iff_fermat2 hp hp2 hE).mpr hF, ?_⟩
      exact (primePower_strongLucas_iff_ordinaryLucas hp hp2 hE 1 (selfridgeQ k)
        (intCast_isUnit_of_coprime (selfridgeQ k) (p ^ E) hg.2.2.2.2)).mpr hL

theorem primePower_acceptsSW_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    AcceptsSW (p ^ E) ↔ AcceptsWW (p ^ E) :=
  ⟨acceptsSW_implies_WW,
    fun h => acceptsSS_implies_SW ((primePower_acceptsSS_iff_WW hp hp2 hE).mpr h)⟩

theorem primePower_acceptsWS_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    AcceptsWS (p ^ E) ↔ AcceptsWW (p ^ E) :=
  ⟨acceptsWS_implies_WW,
    fun h => acceptsSS_implies_WS ((primePower_acceptsSS_iff_WW hp hp2 hE).mpr h)⟩

theorem primePower_bpswSS_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    bpswSS (p ^ E) = true ↔ bpswWW (p ^ E) = true := by
  rw [bpswSS_spec, bpswWW_spec, primePower_acceptsSS_iff_WW hp hp2 hE]

theorem primePower_bpswSW_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    bpswSW (p ^ E) = true ↔ bpswWW (p ^ E) = true := by
  rw [bpswSW_spec, bpswWW_spec, primePower_acceptsSW_iff_WW hp hp2 hE]

theorem primePower_bpswWS_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    bpswWS (p ^ E) = true ↔ bpswWW (p ^ E) = true := by
  rw [bpswWS_spec, bpswWW_spec, primePower_acceptsWS_iff_WW hp hp2 hE]

#print axioms primePower_norm_one_power_implies_strong
#print axioms primePower_strongMR2_iff_fermat2
#print axioms primePower_strongLucas_iff_ordinaryLucas
#print axioms primePower_acceptsSS_iff_WW
#print axioms primePower_bpswSS_iff_WW
#print axioms primePower_bpswSW_iff_WW
#print axioms primePower_bpswWS_iff_WW

end BPSW
