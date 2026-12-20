import BPSW.MinorPlace
import BPSW.MinorSlotDvd
import BPSW.MinorProjective

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorEnvironment


open BPSW.BandFamily BPSW.MinorArray BPSW.MinorPlace BPSW.MinorProjective
open BPSW.MinorFrame BPSW.MinorRoot
variable {J b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

def pool (I : Finset ℕ) (P : ℕ → Finset ℕ) := I.biUnion P
abbrev Env (I : Finset ℕ) (P : ℕ → Finset ℕ) := (p : ↥(pool I P)) → Fin (p.val+1)

def index (X : Arr I P m) (i : ↥I) (j : Fin m) : ↥(pool I P) :=
  ⟨(X j i).val,Finset.mem_biUnion.mpr ⟨i.val,i.property,(X j i).property⟩⟩

def observed (a : Place I P m) (w : Env I P) :=
  ∀ (i : ↥I) (j : Fin m), w (index a.1 i j) = code (a.1 j i).val a.2

noncomputable def actual (I : Finset ℕ) (P : ℕ → Finset ℕ) (u c : ℤ) : Env I P :=
  fun p => code p.val (-c,u)

theorem prime (hf : Family J b I P) (p : ↥(pool I P)) : p.val.Prime := by
  obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp p.property
  exact (Finset.mem_filter.mp (hf.band i hi hp)).2

theorem observed_iff (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    {a : Place I P m} (hx : MinorArray.Unique a.1) (hz : primitive a.2)
    {u c : ℤ} (hc : primitive (u,c)) :
    observed a (actual I P u c) ↔ (total a.1:ℤ) ∣ MinorLine.dot u c a.2 := by
  rw [Int.natCast_dvd,MinorSlotDvd.dvd_iff hf hg _ hx]
  unfold observed
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Int.natCast_dvd,MinorProjective.line (MinorTag.is_prime hf (a.1 j) i) hz hc]
  exact eq_comm

theorem row_primitive {U V : ℕ} {g : Root} (hU : 0 < U) (hV : 0 < V)
    (hg : g ∈ roots U V) : primitive (g.1,c g) := by
  have h := MinorRoot.det hU hV hg
  have hd : (↑(g.1.gcd (c g).natAbs):ℤ) ∣ 1 := by
    rw [← h]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _
    · exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _
  simpa only [primitive,Int.natAbs_natCast,Nat.Coprime] using
    Nat.dvd_one.mp (by simpa only [Int.natCast_dvd,Int.natAbs_one] using hd :
      g.1.gcd (c g).natAbs ∣ 1)

end BPSW.MinorEnvironment

#check @BPSW.MinorEnvironment.prime
#check @BPSW.MinorEnvironment.observed_iff
#check @BPSW.MinorEnvironment.row_primitive
#print axioms BPSW.MinorEnvironment.prime
#print axioms BPSW.MinorEnvironment.observed_iff
#print axioms BPSW.MinorEnvironment.row_primitive
