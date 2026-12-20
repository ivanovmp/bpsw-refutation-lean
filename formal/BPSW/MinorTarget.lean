import BPSW.MinorPieces
import BPSW.MinorGoal
import BPSW.MinorScale

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorTarget


open Filter BPSW.MinorArray BPSW.MinorCell BPSW.MinorMask BPSW.MinorFill
open BPSW.PairTags BPSW.BandFamily BPSW.BandGrid BPSW.TagChoice BPSW.MinorPower

def width (b : ℕ) := M b - 1

def Signed (b y L V : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ)
    (S T : Finset ℕ) (D B : ℕ → ℝ) (F : Tests I P (width b+1))
    (r : ℕ → Tags I P) : Prop :=
  ∀ i ∈ Finset.range b, ‖MinorLayer.sum b (2^y) (tags I P y)
      (coeff S T D B (MinorPieces.piece F r i))‖ ≤ 238*(L:ℝ)*V*↑(2^y:ℕ)/b^16

def Need (J : ℕ) : Prop := ∀ᶠ b : ℕ in atTop,
  ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
  ∀ N k v L V S T D B, Box b N k v y L V S T D B →
    2*M b*MinorBand.R J b I ≤ n b → 2*(M b+1)*MinorBand.R J b I ≤ v →
    512*(n b)^2 ≤ k →
    ∃ F : Tests I P (width b+1), Safe F b (2^v) ∧
      ∀ r : ℕ → Tags I P, (∀ a ∈ tags I P y, product (r a) = a) →
        Signed b y L V I P S T D B F r

theorem bound {J : ℕ} (h : Need J) : MinorGoal.Bound J := by
  intro d hd
  filter_upwards [h,MinorScale.eventual J d (by omega),MinorBand.prime_lower J 222,
    BandGrid.grows J 244,eventually_ge_atTop (2^14+3*J)] with b he hsc hp hg hb
  intro I P hf y ha N v L V S T D B hx
  have hr := MinorBand.bounds (by omega : 0 < b) (by omega) hf
  obtain ⟨hl,hu,hs⟩ := hsc _ _ hr hx.vhigh
  obtain ⟨F,hF,hg'⟩ := he I P hf y ha N _ v L V S T D B hx hl hu hs
  obtain ⟨r,hrr⟩ := MinorFill.select ha
  have hm := (sizes (by omega : 2^14 ≤ b)).2.1
  have hmb : width b ≤ b := (Nat.sub_le _ _).trans hm
  have htb : width b * MinorBand.R J b I < b := by
    have hu' := Nat.mul_le_mul_right (MinorBand.R J b I)
      (show width b ≤ M b + 1 by unfold width; omega)
    rw [mul_assoc] at hu
    have hv := hx.vk.trans (Nat.div_le_self _ _)
    omega
  refine MinorMask.minor hx (by omega)
    (fun a h' => ⟨(PairTags.bounds hf hg y a h').2.1,(PairTags.bounds hf hg y a h').2.2.1⟩)
    ⟨MinorPieces.piece F r,?_,hg' r hrr⟩
  exact MinorPieces.cheap hx hf (by omega) (by omega) hmb htb
    (fun i hi p hp' => (hp I P hf i hi p hp').2.le) hF hg hrr

theorem not_correct_ss (h : Need 8000) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorGoal.not_correct_ss (bound h) ⟨4000,rfl⟩ (by decide)

end BPSW.MinorTarget

#check @BPSW.MinorTarget.bound
#check @BPSW.MinorTarget.not_correct_ss
#print axioms BPSW.MinorTarget.bound
#print axioms BPSW.MinorTarget.not_correct_ss
