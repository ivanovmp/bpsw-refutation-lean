import BPSW.MinorVertex
import BPSW.MinorFlat
import BPSW.MinorPush

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorGraph


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}

def left (r : ℕ → Tags I P) (e : Edge I P m) : Vertex I P (m+1) :=
  (fill e.2.2.1 e.2.2.2 (r e.1.2),e.2.1.1.1,e.2.1.2.2)

def rev (e : Edge I P m) : Edge I P m := (e.1.swap,e.2.1.swap,e.2.2)

def right (r : ℕ → Tags I P) (e : Edge I P m) := left r (rev e)

noncomputable def rate (i : ℕ) (d : Draw I P m) : ℝ :=
  ↑(2^i:ℕ) / ((total d.2:ℝ) * (↑(m+1:ℕ):ℝ)^I.card * MinorProb.V I P)

noncomputable def scalar (b Y i : ℕ) (e : Edge I P m) : ℂ := rate i e.2.2 * phase b Y e

noncomputable def K (F : Tests I P (m+1)) (r : ℕ → Tags I P)
    (b Y i : ℕ) (A S T : Finset ℕ) :=
  MinorPush.kernel (edges F r Y i A S T) (left r) (right r) (scalar b Y i)

theorem reverse_z (e : Edge I P m) : z (rev e) = -z e := by
  simp only [rev,z,Prod.fst_swap,Prod.snd_swap,det,ArcGate.t,neg_sub]

theorem reverse_mem (e : Edge I P m) (he : e ∈ edges F r Y i A S T) :
    rev e ∈ edges F r Y i A S T := by
  obtain ⟨hm,hz,hi,⟨hu,hf,hg⟩,hl,hr⟩ := Finset.mem_filter.mp he
  obtain ⟨hac,hp⟩ := Finset.mem_product.mp hm
  obtain ⟨ha,hc⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hac).1
  obtain ⟨hpp,_⟩ := Finset.mem_product.mp hp
  obtain ⟨hp0,hp1⟩ := Finset.mem_product.mp hpp
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_product.mpr ⟨?_,
    Finset.mem_univ _⟩⟩,?_,hi,⟨hu,hg,hf⟩,hr,hl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,ha⟩,
      (Finset.mem_filter.mp hac).2.symm⟩
  · exact Finset.mem_product.mpr ⟨hp1,hp0⟩
  rw [reverse_z]
  exact Finset.mem_Icc.mpr (abs_le.mp (by rw [abs_neg]; exact abs_le.mpr (Finset.mem_Icc.mp hz)))

theorem phase_rev (b Y : ℕ) (e : Edge I P m) :
    conj (phase b Y e) = phase b Y (rev e) := by
  rw [phase,phase,← MinorKernel.adjoint,reverse_z]
  congr 1
  simp only [rev,Prod.fst_swap,Prod.snd_swap]
  ring

theorem symm (F : Tests I P (m+1)) (r : ℕ → Tags I P)
    (b Y i : ℕ) (A S T : Finset ℕ) (E : Finset (Vertex I P (m+1))) :
    MinorAction.Symm E (K F r b Y i A S T) := by
  refine MinorPush.adjoint _ _ _ _ E rev reverse_mem (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro e _
  rw [scalar,scalar,map_mul,Complex.conj_ofReal,phase_rev]
  rfl

end BPSW.MinorGraph

#check @BPSW.MinorGraph.reverse_mem
#check @BPSW.MinorGraph.phase_rev
#check @BPSW.MinorGraph.symm
#print axioms BPSW.MinorGraph.reverse_mem
#print axioms BPSW.MinorGraph.phase_rev
#print axioms BPSW.MinorGraph.symm
