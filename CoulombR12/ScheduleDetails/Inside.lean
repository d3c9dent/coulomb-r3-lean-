import CoulombR12.ScheduleDetails.Batch

/-! Lift the enhanced group tests through the two-stage reduction, keeping the prescribed deletion and the single-cycle exception. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ScheduleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Sync Reduction Reduction.Blocks
open MaximalForest
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {D M G U : SimpleGraph V}
  {w v : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {N : ℝ} {a b γ : ℕ → ℝ}
  {B T : Finset (Live D M)} {i j : ℕ} {o : Option M.ConnectedComponent}
  {z : M.ConnectedComponent → V} {S K : Finset (Live D M)}
  {L : List (Sym2 V)} {Q : List (M.ConnectedComponent × Live D M)}
attribute [local instance high] bindEq

def Recorded (D M : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (N : ℝ) (a b γ : ℕ → ℝ) (i : ℕ) (L : List (Sym2 V)) (z : V → V) :=
  let U := D.deleteEdges {e | e ∈ L}
  ∃ S Q W H j, j ≤ i + L.length ∧ Pruned left right none (Finset.univ : Finset (Live D M)) S Q ∧
    BoundTrace D M none w a b (fun v => z (pick v)) (Verified D U q w N γ) i S L j W H ∧
    ∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
      ∃ x y, s(x,y) = e.val ∧ M.connectedComponentMk y = v ∧
        (U.deleteEdges {e.val}).Reachable (z y) x

theorem record {ρ : V → V} (mono : ∀ f, Monotone (q f))
    (h : Sealed D M w q N a b γ i L ρ) : Recorded D M w q N a b γ i L ρ := by
  obtain ⟨S₀,Q₀,W,H,j₀,len,pr,trace,orient⟩ := h
  exact ⟨S₀,Q₀,W,H,j₀,len,pr,all_batches mono (fun _ => rfl) trace,orient⟩

def InteriorSteps (D M : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (N : ℝ) (a b γ : ℕ → ℝ) (i : ℕ) (p : Option (Sym2 V)) (Y : List (Sym2 V)) (z : V → V) :=
  match p with
  | some e => ∃ L, Y = e::L ∧ Recorded (D.deleteEdges {e}) M w q N a b γ i L z
  | none => Recorded D M w q N a b γ i Y z ∨
      (graphNullity D = 1 ∧ ∃ e, Y = [e] ∧ b i < w e ∧
        ∃ C : Finset (Sym2 V), e ∈ C ∧ loopSet D C ∧
          (∀ f ∈ C, f ≠ e → f ∈ (D.deleteEdges {e}).edgeSet ∧ w e ≤ w f) ∧
          diam (⋃ f ∈ C, interquartileInterval q f) * w e ≤ N^(-2*γ i))

theorem inside {ρ : V → V} {p : Option (Sym2 V)} (mono : ∀ f, Monotone (q f))
    (h : InsideTrace D M w q N a b γ i p L ρ) :
    InteriorSteps D M w q N a b γ i p L ρ := by
  cases p with
  | some e =>
    obtain ⟨Y,eq,t⟩ := h
    exact ⟨Y,eq,record mono t⟩
  | none =>
    rcases h with t|⟨one,e,eq,c,C,m,cy,edges,span⟩
    · exact .inl (record mono t)
    · refine .inr ⟨one,e,eq,c,C,m,cy,edges,?_⟩
      rwa [CycleTimes.diameter q mono C ⟨e,m⟩,neg_mul]

end
end CoulombR12.ScheduleDetails
