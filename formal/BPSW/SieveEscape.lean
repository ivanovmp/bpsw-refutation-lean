import BPSW.SieveLandau
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped Classical
open Metric DirichletCharacter BPSW.SievePage BPSW.SieveLandau

namespace BPSW.SieveEscape

private theorem fixed (i : Family) :
    ∃ B : ℕ, ∀ R : ℕ, B ≤ R → ¬Exceptional R (scale R) i := by
  by_cases h : ∃ T : ℕ, Exceptional T (scale T) i
  · obtain ⟨_,hq,_,hp,hn,_⟩ := h
    have hne : i.2 ≠ 1 :=
      fun he => hq.ne' (hp.symm.trans (eq_one_iff_conductor_eq_one.mp he))
    have hc := (differentiable_LFunction hne).continuous.continuousAt (x := 1)
    have hu := hc.eventually_ne (LFunction_apply_one_ne_zero hne)
    obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff_ball.mp hu
    obtain ⟨B,hB⟩ := shrink ε hε
    refine ⟨B,fun R hr => ?_⟩
    rintro ⟨_,_,_,_,ρ,hρ,hzero⟩
    have hs := (hB R hr).2
    exact hb ρ (mem_ball.mpr (by linarith only [hs,hε, mem_closedBall.mp hρ])) hzero
  · exact ⟨0,fun R _ hi => h ⟨R,hi⟩⟩

theorem escape (D : ℕ) : ∃ B : ℕ, ∀ R : ℕ, B ≤ R →
    ∀ i, Exceptional R (scale R) i → D < i.1 := by
  choose b hb using fixed
  let S := (Finset.Ioc 1 D).sigma fun n => (Finset.univ : Finset (DirichletCharacter ℂ n))
  refine ⟨S.sup b,?_⟩
  intro R hr i hi
  by_contra! hle
  have hm : i ∈ S := Finset.mem_sigma.mpr
    ⟨Finset.mem_Ioc.mpr ⟨hi.1,hle⟩,Finset.mem_univ _⟩
  exact hb i R ((Finset.le_sup (f := b) hm).trans hr) hi

end BPSW.SieveEscape

#check @BPSW.SieveEscape.escape
#print axioms BPSW.SieveEscape.escape
