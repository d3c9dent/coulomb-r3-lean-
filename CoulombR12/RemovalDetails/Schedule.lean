import CoulombR12.RemovalDetails.Cut

/-! The strict unrooted deletion count, recovered directly from the recorded reduction trace. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RemovalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Sync Reduction Reduction.Blocks
open CoulombR3.Section1 CoulombR3.Section3
attribute [local instance high] Coordinates.Replay.liveEq

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {w : Sym2 V → ℝ} {a b γ : ℕ → ℝ} {i j : ℕ} {N : ℝ}
    {L : List (Sym2 V)} {S H : Finset (Live G F)} {P : List (F.ConnectedComponent × Live G F)}
    {z : F.ConnectedComponent → V} {o : Option F.ConnectedComponent}

omit [DecidableEq V] in
lemma plain_run {C : List (Live G F)}
    (r : RootRun G F o w a b z i S C P H) :
    Run left right o (fun e : Live G F => w e.val) a b i S C P H := by
  induction r with
  | done u v => exact .done u v
  | next u v y _ _ h => exact .next u v y h

omit [DecidableEq V] in
lemma trace {pay : ℕ → Finset (Live G F) → Finset (Live G F) → Prop}
    (t : BoundTrace G F o w a b z pay i S L j P H) :
    Schedule G F o w a b i S L j := by
  induction t with
  | stop r => exact .stop (plain_run r)
  | batch r c l d u s ac q _ _ h => exact .batch (plain_run r) c l d u s ac q h

lemma schedule (c : G.Connected) (sub : F ≤ G) (ac : F.IsAcyclic)
    (p : Pruned left right none Finset.univ S P)
    (s : Schedule G F none w a b i S L j) :
    L.length ≤ 2*graphNullity G - 1 := by
  obtain ⟨R,rfl,nd,rs,tree,paid⟩ := trace_forest ac s
  let U := Finset.univ \ R.toFinset
  have pr : Pruned left right none U (S \ R.toFinset) P := by
    simpa [U] using prune_append p rs (.stop _)
  have au := peel_lift pr tree
  rw [List.length_map]
  obtain ⟨x⟩ := c.nonempty
  let z := F.connectedComponentMk x
  have count : U.card + Fintype.card (liftGraph U).ConnectedComponent = Fintype.card F.ConnectedComponent := by
    simp only [Fintype.card_eq_nat_card]; exact live_count au
  have bound := unrooted left right (quotient_link c) U
    (color U) (onto_color U) (fun e => mono_color e) (by
      intro y free e h
      by_cases m : e ∈ S
      · exact paid U (prune_order pr).1 au y (by simp) free e m h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun r => m (rs r)⟩) z count
  have sz : U.card = Fintype.card (Live G F) - R.length := by
    unfold U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,List.toFinset_card_of_nodup nd]
  have le : R.length ≤ Fintype.card (Live G F) := by
    rw [← List.toFinset_card_of_nodup nd]; exact Finset.card_le_univ _
  have qr := quotient_rank c sub
  rw [← Fintype.card_eq_nat_card,← Fintype.card_eq_nat_card] at qr
  omega

theorem sealed_length (c : G.Connected) (sub : F ≤ G) (mt : Matching F)
    {q : Sym2 V → ℝ → ℝ} {s : V → V} (h : Sealed G F w q N a b γ i L s) :
    L.length ≤ 2*graphNullity G - 1 := by
  obtain ⟨_,_,_,_,_,_,p,t,_⟩ := h
  exact schedule c sub (matching_acyclic mt) p (trace t)

end
end CoulombR12.RemovalDetails
