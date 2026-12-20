import BPSW.PairTags
import BPSW.SignalMultiplicity

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators

namespace BPSW.SignalTuples

theorem bound {A I : Finset ℕ} {P : ℕ → Finset ℕ} {y J n K : ℕ}
    (hA : A ⊆ PairTags.tags I P y) (hI : I.card = K)
    (hp : ∀ i ∈ I, ∀ p ∈ P i, p.Prime) :
    ((Finset.univ : Finset (Fin J → ↥A)).filter (fun f => ∏ i, (f i).val = n)).card ≤
      (K*J).factorial := by
  classical
  have hex (a : ↥A) : ∃ t : TagChoice.Tags I P, TagChoice.product t = a.val := by
    obtain ⟨t, _, he⟩ := Finset.mem_image.mp (hA a.property)
    exact ⟨t, he⟩
  choose labels hlabels using hex
  let encode (f : Fin J → ↥A) (i : Fin J × ↥I) : ℕ := (labels (f i.1) i.2).val
  have hrow (f : Fin J → ↥A) (i : Fin J) : (∏ j : ↥I, encode f (i,j)) = (f i).val :=
    hlabels (f i)
  have hprod (f : Fin J → ↥A) : (∏ i : Fin J × ↥I, encode f i) = ∏ i, (f i).val := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => hrow f i
  have hinj : Function.Injective encode := by
    intro f g he
    funext i
    apply Subtype.ext
    rw [← hrow f i, ← hrow g i, he]
  let E := (Finset.univ : Finset (Fin J → ↥A)).filter (fun f => ∏ i, (f i).val = n)
  have hcount : (E.image encode).card ≤ (Fintype.card (Fin J × ↥I)).factorial := by
    apply SignalMultiplicity.bound (n := n)
    intro w hw
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨?_, (hprod f).trans (Finset.mem_filter.mp hf).2⟩
    intro i
    exact hp i.2 i.2.property _ (labels (f i.1) i.2).property
  change E.card ≤ _
  rw [Finset.card_image_of_injective E hinj] at hcount
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hI, Nat.mul_comm J K] using hcount

end BPSW.SignalTuples

#check @BPSW.SignalTuples.bound
#print axioms BPSW.SignalTuples.bound