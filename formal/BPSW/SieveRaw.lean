import BPSW.SieveGeometry
import BPSW.SieveCancel

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMask BPSW.SieveScreen

namespace BPSW.SieveRaw

variable {P : ℕ} {C : Finset (U P)} {except : Packet → Prop} {T : Finset ℕ}
    {w : ℕ → ℝ} {M : ℝ}

structure Balanced (C : Finset (U P)) (except : Packet → Prop) : Prop where
  cancel : Cancel C except
  omitSigns : P.Prime → 1 ∉ C ∧ -1 ∉ C
  density : (3/4:ℝ) * Nat.totient P ≤ C.card

theorem trivial : Balanced (Finset.univ : Finset (U 1)) (fun _ => False) := by
  refine ⟨fun _ _ _ h => False.elim h,fun h => False.elim (Nat.not_prime_one h),?_⟩
  rw [Finset.card_univ,ZMod.card_units_eq_totient,Nat.totient_one]
  norm_num

theorem single {q : ℕ} [Fact P.Prime] [NeZero q] (hp : 17 ≤ P) (hc : P.Coprime q)
    (χ : DirichletCharacter ℂ (P*q)) (hi : χ.IsPrimitive) (hχ : χ^2 = 1) :
    ∃ C : Finset (U P), Balanced C (fun i => i = ⟨P*q,χ⟩) := by
  obtain ⟨C,h1,h2,hs,hz⟩ := SieveCancel.single hp hc χ hi hχ
  exact ⟨C,hz,fun _ => ⟨h1,h2⟩,hs⟩

theorem raw (hc : Balanced C except) (hm : 0 < M) (hw : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ M)
    (ht : ∀ a ∈ T, w a ≠ 0 → a.Prime) : Raw T P (masked C w) M := by
  refine ⟨hm,?_,?_⟩
  · intro a ha
    unfold masked
    split
    · exact hw a ha
    · exact ⟨le_rfl,hm.le⟩
  intro a ha hh
  unfold masked at hh
  split at hh
  · next hu =>
    have hp := ht a ha hh.ne'
    refine ⟨hp,?_⟩
    intro hP hd
    letI : Fact P.Prime := ⟨hP⟩
    obtain ⟨x,hx,he⟩ := hu
    have hz : ((a^2-1 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (one_le_pow₀ hp.one_le), Nat.cast_pow, Nat.cast_one, ← he,sub_eq_zero] at hz
    rcases sq_eq_one_iff.mp hz with h | h
    · exact (hc.omitSigns hP).1 ((show x = 1 from Units.ext h) ▸ hx)
    · exact (hc.omitSigns hP).2 ((show x = -1 from Units.ext h) ▸ hx)
  · exact False.elim (lt_irrefl _ hh)

end BPSW.SieveRaw

#check @BPSW.SieveRaw.trivial
#check @BPSW.SieveRaw.single
#check @BPSW.SieveRaw.raw
#print axioms BPSW.SieveRaw.trivial
#print axioms BPSW.SieveRaw.single
#print axioms BPSW.SieveRaw.raw
