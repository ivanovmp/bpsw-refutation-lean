import BPSW.PaidFamily
import BPSW.HitPaid

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidModulus BPSW.PaidPoint BPSW.PaidFamily
open BPSW.HitDesign BPSW.HitPaid

namespace BPSW.PaidDesign

variable {X : ℕ} (f : Family X)

noncomputable def rep (i : ℕ) : (ZMod (modulusD f))ˣ :=
  if h : i ∈ f.W then ZMod.unitOfCoprime i (unit f h).1 else 1

abbrev support (i : ↥f.W) := PaidFamily.labels f i.val

structure Setup (f : Family X) where
  D : ℕ
  z : ℕ
  ρ : ℝ
  η : ℝ
  p : ℕ → ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  width : ∀ i, (support f i).card ≤ D
  prob : ∀ r ∈ f.S, 0 ≤ p r ∧ p r ≤ 1
  small : ∀ r ∈ f.S, 2 * p r ≤ (r : ℝ) ^ (-89 / 100 : ℝ)
  hz : 0 < z
  hs : ∀ r ∈ f.S, z ≤ r
  pop : 93 * Real.log X ≤ 100 * Real.log f.W.card
  hρ : 0 < ρ
  hη : 0 ≤ η
  hi : ∀ r ∈ f.S, p r ≤ η
  feasible : ∀ i, 2*ρ ≤ ∏ r ∈ support f i, p r

variable {f} (s : Setup f)

noncomputable def pool : Pool ↥f.W (modulusD f) where
  b := Subtype.val
  inj := Subtype.val_injective
  prime i := f.prime _ i.property
  v := rep f
  S := f.S
  highPrime r hr := (f.carries r hr).1
  disj := by
    intro r hr i h
    subst r
    have hu := (unit f i.property).2
    exact (f.prime _ i.property).coprime_iff_not_dvd.mp hu (Finset.dvd_prod_of_mem id hr)
  I := Finset.univ
  w := support f
  sub _ _ := Finset.inter_subset_right
  D := s.D
  width := s.width
  p := s.p
  prob := s.prob
  small := s.small
  X := X
  z := s.z
  hz := s.hz
  hX := (by decide : 1 < 13).trans_le (supports f).large
  hx i := (Nat.le_succ i.val).trans (f.interval _ i.property).1
  hs := by
    intro r hr
    obtain ⟨_,_,p,hp,hd⟩ := f.carries r hr
    exact ⟨s.hs r hr,(Nat.le_of_dvd (by omega) hd).trans (f.interval p hp).1⟩
  pop := by rw [Fintype.card_coe]; exact s.pop
  ρ := s.ρ
  R := s.ρ * (f.W.card:ℝ) / 8
  η := s.η
  hR := by
    have h := s.hρ
    have hh := Finset.card_pos.mpr f.nonempty
    positivity
  hρ := s.hρ
  rate := by rw [Fintype.card_coe]; exact le_of_eq (by ring)
  hη := s.hη
  hi := s.hi
  feasible i _ := s.feasible i
  K := s.K
  degree := s.degree
  s := s.s
  m := s.m
  qmax := s.qmax

theorem paid (F : Finset ↥f.W) (hf : F.Nonempty) (he : ∀ i ∈ F, support f i = ∅) :
    ∃ D : Paid (pool s), D.F = F := by
  obtain ⟨t,ht,ht2,h1,h2⟩ := target (supports f)
  refine ⟨⟨F,hf,t,small (supports f),ht,ht2,?_,?_,?_,?_⟩,rfl⟩
  · intro i
    change (rep f i.val : ZMod (modulusD f)) = i.val
    rw [rep,dif_pos i.property,ZMod.coe_unitOfCoprime]
  · exact fun i => f.signs i.val i.property
  · intro i hi
    have hc := covers f i.property
    change Covers (supports f) i.val (support f i) at hc
    rw [he i hi] at hc
    exact old hc h1 h2
  · exact fun i _ => old (covers f i.property) h1 h2

end BPSW.PaidDesign

#check @BPSW.PaidDesign.paid
#print axioms BPSW.PaidDesign.paid
