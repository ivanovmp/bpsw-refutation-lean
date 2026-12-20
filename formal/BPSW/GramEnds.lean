import BPSW.GramTagLift

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramEnds


open MinorCase MinorMidpoint MinorTarget MinorArray MinorEnvironment
open MinorLine (Vec det)
open GramTagLift (Index)
open PairTags (tags)
open MinorEdgeSpacing (prim)
variable {d : Data} {t : Point}

abbrev Draw (d : Data) := MinorPad.Draw d.I d.P (width d.b)
abbrev Filler (d : Data) := Arr d.I d.P (width d.b)
abbrev Selection (d : Data) := Pick d.I (width d.b+1)

def site (d : Data) (r : Draw d) (x : Index) : Site d :=
  (fill r.1 r.2 (d.r x.2),x.1)

def Allowed (d : Data) (r : Draw d) :=
  Nat.log 2 (total r.2) = d.i ∧ MinorArray.Unique r.2

noncomputable def ends (d : Data) (t : Point) (r : Draw d) :=
  (MinorPlace.clip (Z d) ×ˢ tags d.I d.P d.y).filter fun x =>
    site d r x ∈ space d t ∧ ∀ i j, r.2 j i ≠ d.r x.2 i

noncomputable def seen (d : Data) (t : Point) (r : Draw d) (w : Choice d) :=
  (ends d t r).filter fun x => observed (r.2,x.1) w

variable {r : Draw d} {x y : Index} {w : Choice d}

theorem mem : x ∈ ends d t r ↔ (x.1 ∈ MinorPlace.clip (Z d) ∧ x.2 ∈ tags d.I d.P d.y) ∧
    site d r x ∈ space d t ∧ ∀ i j, r.2 j i ≠ d.r x.2 i := by
  simp only [ends,Finset.mem_filter,Finset.mem_product]

theorem holds : x ∈ seen d t r w ↔ x ∈ ends d t r ∧ observed (r.2,x.1) w :=
  Finset.mem_filter

theorem recover (hx : x ∈ ends d t r) :
    TagChoice.product (fun i => (site d r x).1 (r.1 i) i) = x.2 := by
  simp only [site,fill_apply_same]
  exact d.sec _ (mem.mp hx).1.2

theorem delete (d : Data) (r : Draw d) (x : Index) :
    MinorMenu.drop (site d r x).1 r.1 = r.2 := by
  funext j i
  exact fill_apply_succAbove _ _ _ i j

theorem inject {q : Selection d} {D D' : Filler d}
    (hx : x ∈ ends d t (q,D)) (hy : y ∈ ends d t (q,D'))
    (he : site d (q,D) x = site d (q,D') y) : D = D' ∧ x = y := by
  have hd := congrArg (fun z : Site d => MinorMenu.drop z.1 q) he
  change MinorMenu.drop (site d (q,D) x).1 (q,D).1 =
      MinorMenu.drop (site d (q,D') y).1 (q,D').1 at hd
  rw [delete,delete] at hd
  refine ⟨hd,Prod.ext (congrArg Prod.snd he) ?_⟩
  rw [← recover hx,← recover hy,he]

theorem common (hr : Allowed d r) (hx : x ∈ seen d t r w) (hy : y ∈ seen d t r w) :
    (total r.2:ℤ) ∣ det x.1 y.1 := by
  obtain ⟨hx,h1⟩ := holds.mp hx
  obtain ⟨hy,h2⟩ := holds.mp hy
  rw [Int.natCast_dvd,MinorSlotDvd.dvd_iff d.hf (le_trans (by decide) d.hg) _ hr.2]
  intro i j
  rw [← Int.natCast_dvd]
  exact (MinorProjective.eq_iff (MinorTag.is_prime d.hf (r.2 j) i)
    (prim (mem.mp hx).2.1) (prim (mem.mp hy).2.1)).mp ((h1 i j).symm.trans (h2 i j))

theorem valid (hr : Allowed d r) (t : Point) (w : Choice d) :
    GramPhysical.Valid d t ((seen d t r w).image Prod.fst) (total r.2) := by
  refine ⟨?_,?_,?_⟩
  · rw [← hr.1]
    exact Nat.pow_log_le_self _ (MinorPieces.size d.hf r.2).1.ne'
  · intro z hz u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact common hr hx hy
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(site d r x).1,r.1,(mem.mp (holds.mp hx).1).2.1,by rw [delete]⟩

end BPSW.GramEnds

#check @BPSW.GramEnds.mem
#check @BPSW.GramEnds.holds
#check @BPSW.GramEnds.recover
#check @BPSW.GramEnds.delete
#check @BPSW.GramEnds.inject
#check @BPSW.GramEnds.common
#check @BPSW.GramEnds.valid
#print axioms BPSW.GramEnds.mem
#print axioms BPSW.GramEnds.holds
#print axioms BPSW.GramEnds.recover
#print axioms BPSW.GramEnds.delete
#print axioms BPSW.GramEnds.inject
#print axioms BPSW.GramEnds.common
#print axioms BPSW.GramEnds.valid
