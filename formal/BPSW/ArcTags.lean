import BPSW.PairTags
import BPSW.TagRange

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators Classical

namespace BPSW.ArcTags

open BPSW.BoxDyadic BPSW.BandGrid BPSW.BandFamily BPSW.TagChoice

theorem bounds {s m K y : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hb : 0 < bits s m) (hK : 1 ≤ K) (hg : K+2244 ≤ g K (bits s m))
    (h : Family K (bits s m) I P) :
    ∀ a ∈ PairTags.tags I P y, 1 < a ∧ 2^y ≤ a ∧ a < 2*2^y ∧
      ∀ q : ℕ, q.Prime → q ∣ a → (bits s m)^224 < q ∧ q ≤ SlotCut.W s m := by
  intro a ha
  obtain ⟨hpos, hlo, hhi, _⟩ := PairTags.bounds h (by omega) y a ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  have hy : Nat.log 2 (product f) = y := (Finset.mem_filter.mp hf).2
  have hmax : max (K+3) 32 ≤ g K (bits s m) := max_le (by omega) (by omega)
  have hyi : y+3 ≤ SlotCut.index s m := by
    simpa only [hy] using (TagRange.bounds hb hmax h hK f).2.2.2
  have hW : 2*2^y ≤ SlotCut.W s m := by
    change 2*2^y ≤ 2^SlotCut.index s m
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp (j : ↥I) : (f j).val.Prime :=
    (Finset.mem_filter.mp (h.band _ j.property (f j).property)).2
  have hI : I.Nonempty := Finset.card_pos.mp (by rw [h.card]; exact hK)
  obtain ⟨i, hi⟩ := hI
  let j : ↥I := ⟨i, hi⟩
  have hdiv : (f j).val ∣ product f :=
    Finset.dvd_prod_of_mem (fun v => (f v).val) (Finset.mem_univ j)
  have hgt : 1 < product f := (hp j).one_lt.trans_le (Nat.le_of_dvd hpos hdiv)
  refine ⟨hgt, hlo, hhi, ?_⟩
  intro q hq hqd
  obtain ⟨j', _, hj'⟩ := (hq.prime.dvd_finsetProd_iff (fun v => (f v).val)).mp hqd
  have he := ((Nat.dvd_prime (hp j')).mp hj').resolve_left hq.ne_one
  have hband := Finset.mem_filter.mp (h.band _ j'.property (f j').property)
  have hl := (BandSize.lower (K := K) (b := bits s m) (C := 224) (by omega) j').2.trans_lt
    (Finset.mem_Ioc.mp hband.1).1
  exact ⟨by simpa only [he] using hl, (Nat.le_of_dvd hpos hqd).trans (hhi.le.trans hW)⟩

end BPSW.ArcTags

#check @BPSW.ArcTags.bounds
#print axioms BPSW.ArcTags.bounds