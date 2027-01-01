import CoulombR12.ProjectionDetails.Weights

/-! One unoriented stamped representative per retained chain suffices. The marks cost at most (r + 1) (k + 1)^r. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ProjectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
set_option synthInstance.maxSize 8192

open SimpleGraph
variable {V : Type u} {S : Type v} {G : SimpleGraph V} [Fintype V] [Fintype S]

theorem records
    {Y L : Type*} [Fintype L] (J : ConnStampedSubgraph G S) (r : ℕ) (hr : 1 ≤ r)
    (marks : Y → Finset V) (chain : Y → L → Set (Sym2 V))
    (hmark : ∀ y, marks y ⊆ J.1.sub.verts.toFinset ∧ (marks y).card ≤ r)
    (hnonempty : ∀ y i, (chain y i).Nonempty)
    (hclass : ∀ y i e, e ∈ chain y i →
      e ∈ J.1.sub.edgeSet ∧
        {f ∈ J.1.sub.edgeSet | edgeEquivOn J.1.sub.edgeSet (marks y) e f} = chain y i)
    (hrecover : Function.Injective chain) :
    Nat.card Y ≤ (r + 1) * (edgeCount J.1 + 1) ^ (r + Fintype.card L) := by
  classical
  let markChoices := J.1.sub.verts.toFinset.powerset.filter fun M => M.card ≤ r
  let k := edgeCount J.1
  let d := Fintype.card L
  choose edge hedge using hnonempty
  let encode : Y → markChoices × (L → J.1.sub.edgeSet) := fun y =>
    (⟨marks y, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hmark y).1, (hmark y).2⟩⟩,
      fun i => ⟨edge y i, (hclass y i _ (hedge y i)).1⟩)
  have hinj : Function.Injective encode := by
    intro y z h
    have hm := congrArg (fun a : markChoices × (L → J.1.sub.edgeSet) => a.1.1) h
    apply hrecover
    funext i
    have he := congrArg (fun a : markChoices × (L → J.1.sub.edgeSet) => (a.2 i).1) h
    change marks y = marks z at hm
    change edge y i = edge z i at he
    rw [← (hclass y i _ (hedge y i)).2, ← (hclass z i _ (hedge z i)).2, hm, he]
  have hcard := Nat.card_le_card_of_injective encode hinj
  have hE : Fintype.card J.1.sub.edgeSet = k := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [Nat.card_eq_fintype_card (α := markChoices × (L → J.1.sub.edgeSet)), Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fun, hE] at hcard
  calc
    _ ≤ markChoices.card * k ^ d := hcard
    _ ≤ (r + 1) * (k + 1)^r * (k + 1)^d := by
      apply Nat.mul_le_mul
      · simpa [k, markChoices] using card_markOrientationData_le J r 0 hr
      · exact Nat.pow_le_pow_left (by omega) _
    _ = _ := by rw [mul_assoc, ← pow_add]

theorem recover
    {H J : ConnStampedSubgraph G S} (hH : H.1.sub.edgeSet.Nonempty)
    (heq : H.1.stamp = J.1.stamp) : H = J := by
  apply Subtype.ext
  have hEdge : H.1.sub.edgeSet = J.1.sub.edgeSet := by
    ext e
    rw [← H.1.stamp_support, ← J.1.stamp_support, heq]
  have hJ : J.1.sub.edgeSet.Nonempty := hEdge ▸ hH
  have hSupp : H.1.sub.support = J.1.sub.support := by
    ext v
    simp only [SimpleGraph.Subgraph.mem_support, ← SimpleGraph.Subgraph.mem_edgeSet]
    rw [hEdge]
  refine StampedSubgraph.ext ?_ heq
  apply SimpleGraph.Subgraph.ext
  · rw [verts_eq_support_of_connected_of_edgeSet_nonempty H.1 H.2 hH,
      verts_eq_support_of_connected_of_edgeSet_nonempty J.1 J.2 hJ, hSupp]
  · funext u v
    exact propext (by rw [← SimpleGraph.Subgraph.mem_edgeSet,
      ← SimpleGraph.Subgraph.mem_edgeSet, hEdge])

theorem choose_positions {I : Type} [Fintype I] [DecidableEq I] (i a : I) {p : ℕ}
    (hcard : Fintype.card I = p + 1) :
    Fintype.card {j : I // j ≠ i ∧ j ≠ a} ≤ p := by
  let f : {j : I // j ≠ i ∧ j ≠ a} → {j : I // j ≠ i} := fun j => ⟨j, j.2.1⟩
  have t := Fintype.card_le_of_injective f
    (fun j k e => Subtype.ext (congrArg (fun x : {j : I // j ≠ i} => x.1) e))
  simpa [Fintype.card_subtype_compl, hcard] using t

end
end CoulombR12.ProjectionDetails
