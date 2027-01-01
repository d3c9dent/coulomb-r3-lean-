import CoulombR12.ChoiceCount.Theorem
import CoulombR12.Seeds.Masks
import CoulombR12.Budget.Scales

/-! All actual masks including both subtree choices, and an optional orientation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChoiceCount
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Coordinates Coordinates.Range Coordinates.Replay
open FirstEquality Counting
variable {N n k m g J : ℕ} {H : Full N} {r : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.J

open TreeVolume (Ed)
open Selection (levels)

/-- Count the actual masks in the two estimates. In the ordinary
case the rank identity is part of compatibility with a history. -/
def masks : Record r H → ℕ
  | .inl ⟨_,a⟩ => if (Anchors.marks a.q a.F).card ≤ r.g then Fintype.card (Selection.Masks a) else 0
  | .inr a => Fintype.card (Seeds.Masks a)

lemma plain_masks {i : Fin r.g} {a : Ticket r i.val H}
    {P : GroupSystem N} {B : VlasovBackground} {A : Passages.Graph.Settings}
    {hn : 3 ≤ N} {hc : P.cls = fun _ => 0} (p : CoulombR12.Plain.Compatible r B A k hn hc a) :
    masks (Sum.inl ⟨i,a⟩ : Record r H) = Fintype.card (Selection.Masks a) := by
  have h : (Anchors.marks a.q a.F).card ≤ r.g := by
    have := p.split
    omega
  simp only [masks,ite_eq_left h]

lemma count_le {q : Branch H} (span : q.tree ≤ H.coe) (tree : q.tree.IsTree) :
    Selection.count r q ≤ 8^H.edgeSet.ncard * levels N^(2*r.g) := by
  have h := size_split span tree
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma masks_le (p : Record r H) : masks p ≤ 8^H.edgeSet.ncard * levels N^(2*r.g) := by
  rcases p with ⟨i,a⟩|a
  · simp only [masks]
    split
    · exact (Selection.count_le a ‹_›).trans (count_le a.span a.tree)
    exact Nat.zero_le _
  exact (Seeds.count_le a).trans (count_le a.span a.tree)

/-- Also allow an arbitrary vertex choice and an orientation bit
for every edge of the original graph. -/
def multiplicity (a : Record r H) :=
  masks a * Fintype.card H.verts * 2^H.edgeSet.ncard

lemma multiplicity_le (a : Record r H) {L : ℕ} (l : levels N = L+1) (e : H.edgeSet.ncard = k) :
    multiplicity a ≤ Fintype.card (Extra r.g k L) * 4^k := by
  have v := describe a
  have h := Nat.mul_le_mul (masks_le a) v.1
  refine (Nat.mul_le_mul_right (2^H.edgeSet.ncard) h).trans_eq ?_
  rw [e,l,extra_card]
  rw [show (8:ℕ)^k = 4^k * 2^k by rw [← mul_pow];rfl,show (4:ℕ)^k = 2^k * 2^k by rw [← mul_pow];rfl]
  ring

end
end CoulombR12.ChoiceCount
