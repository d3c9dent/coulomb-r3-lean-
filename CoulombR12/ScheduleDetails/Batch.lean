import CoulombR12.MaximalForest.Sum
import CoulombR12.SynchronousDetails.Intervals
import CoulombR12.ForestRules.Theorem

/-! Every simultaneous group is a maximum spanning forest for the actual live weights. Its lifted cycles satisfy the metric diameter bound on the retained forest. -/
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

def Verified (G U : SimpleGraph V) (q : Sym2 V → ℝ → ℝ) (w : Sym2 V → ℝ)
    (N : ℝ) (γ : ℕ → ℝ) (i : ℕ) (B T : Finset (Live D M)) :=
  (∀ x y, (liftGraph B).Reachable x y ↔ (liftGraph T).Reachable x y) ∧
  (∀ R ⊆ B, (liftGraph R).IsAcyclic →
    (∀ x y, (liftGraph B).Reachable x y → (liftGraph R).Reachable x y) →
    ∑ f ∈ R, w f.val ≤ ∑ f ∈ T, w f.val) ∧
  ∀ e ∈ B \ T, ∃ C : Finset (Sym2 V), e.val ∈ C ∧ loopSet G C ∧
    (∀ f ∈ C, f ≠ e.val → f ∈ (liftGraph T).edgeSet ∧ f ∈ U.edgeSet ∧ w e.val ≤ w f) ∧
    diam (⋃ f ∈ C, interquartileInterval q f) * w e.val ≤ N^(-2*γ i)

theorem certified (mono : ∀ f, Monotone (q f)) (live : ∀ f : Live D M, v f.val = w f.val)
    (sub : T ⊆ B) (ac : (liftGraph T).IsAcyclic) (ch : Chords B T v)
    (pay : BatchSync G U q w N γ i B T) :
    Verified G U q w N γ i B T := by
  refine ⟨spans ch sub,?_,?_⟩
  · intro R other tree span
    have s := (maximum ch sub ac other tree span).2
    simpa only [live] using s
  · intro e he
    obtain ⟨C,m,l,s,g⟩ := pay e he
    refine ⟨C,m,l,s,?_⟩
    rwa [CycleTimes.diameter q mono C ⟨e.val,m⟩,neg_mul]

theorem all_batches (mono : ∀ f, Monotone (q f))
    (live : ∀ f : Live D M, v f.val = w f.val)
    (s : BoundTrace D M o v a b z (BatchSync G U q w N γ) i S L j Q K) :
    BoundTrace D M o v a b z (Verified G U q w N γ) i S L j Q K := by
  induction s with
  | stop r => exact .stop r
  | batch r c link core ready sub ac ch pay _ ih =>
    exact .batch r c link core ready sub ac ch (certified mono live sub ac ch pay) ih

theorem exterior (mono : ∀ f, Monotone (q f))
    (s : BoundTrace D M o (priority M w) a b z (BatchSync G U q w N γ) i S L j Q K) :
    BoundTrace D M o (priority M w) a b z (Verified G U q w N γ) i S L j Q K :=
  all_batches mono (fun f => ite_eq_right f.property.2) s

end
end CoulombR12.ScheduleDetails
