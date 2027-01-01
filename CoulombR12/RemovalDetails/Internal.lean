import CoulombR12.RemovalDetails.Schedule
import CoulombR3.Section3.SeedCounts

/-! The internal prescribed deletion uses one unit of cycle rank, including the single-cycle boundary. -/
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

lemma none_length (c : G.Connected) (sub : F ≤ G) (ac : F.IsAcyclic)
    (h : Scheduled G F w none a b i L) :
    L.length ≤ 2*graphNullity G - 1 := by
  obtain ⟨_,_,_,p,s,_⟩ := h
  exact schedule c sub ac p s

theorem internal (c : G.Connected) (sub : F ≤ G) (mt : Matching F)
    {p : Option (Sym2 V)} (s : ScheduledInternal G F w a b i p L)
    (ask : ∀ e, p = some e → e ∈ cyclic G ∧ e ∉ F.edgeSet)
    : L.length ≤ 2*graphNullity G - 1 := by
  cases p with
  | none =>
    simp only [ScheduledInternal] at s
    split at s
    · obtain ⟨x,_,rfl,_⟩ := s; rw [List.length_singleton]; omega
    have t := none_length c sub (matching_acyclic mt) s
    omega
  | some e =>
    obtain ⟨M,rfl,u,_⟩ := s
    obtain ⟨z,f⟩ := ask e rfl
    obtain ⟨hc,hg,_⟩ := prescribed c z M
    have d : F ≤ G.deleteEdges {e} := by
      intro x y h
      refine deleteEdges_adj.mpr ⟨sub h,fun m => f ?_⟩
      rw [← (show s(x,y) = e from m)]
      exact h
    have t := none_length hc d (matching_acyclic mt) u
    rw [List.length_cons]; omega

end
end CoulombR12.RemovalDetails
