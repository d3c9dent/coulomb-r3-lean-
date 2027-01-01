import CoulombR12.ShortRank.Lap

/-! R12 short-cover version of ATG RetainOff. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortRank
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles SimpleGraph Section2.Sync
open TreeVolume hiding scale
open scoped Interval ContDiff
open TwoChords TwoChords.CoreGraph Lag FirstEquality
open CoulombR12.CoverCuts (Splits Along)
set_option linter.unusedSectionVars false
variable {B : ExtendedBackground} {L : RoughSpatialField}
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

open SimpleGraph.Walk Reduction.Blocks
variable {M : Model V} {L₁ : Scene B V} {l : CoreGraph.Ring G}
    {Y₁ : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ}
    {data : ShortTwo.Preserves B L}
    {c₁ : G.Walk x x}

namespace Model

variable {R₁ : ℝ} {h : Lag.Circuit V} {P₀ : l.rim → PhasePoint}
    {H₀ : l.rim → ℝ}

lemma off_sub (G : SimpleGraph V) (S : Finset V) :
    (outside G S).edgeFinset ⊆ G.edgeFinset := by
  intro e m
  obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
  exact SimpleGraph.mem_edgeFinset.mpr (show G.Adj x y from
    outside_le (show (outside G S).Adj x y from SimpleGraph.mem_edgeFinset.mp m))

lemma off_eq (l : CoreGraph.Ring G) :
    G.edgeFinset \ (outside G l.rimᶜ).edgeFinset = l.arcs := (no_chord l.clean).symm

lemma edge_split (l : CoreGraph.Ring G) :
    G.edgeFinset = Finset.univ.image l.label ∪ (outside G l.rimᶜ).edgeFinset := by
  have e : Finset.univ.image l.label = l.arcs := by
    ext i
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨by rintro ⟨j,rfl⟩;exact l.in_arcs _,l.from_label⟩
  rw [e,←off_eq l, Finset.sdiff_union_of_subset (off_sub ..)]

lemma stamped_ok (m : M.stamped E J Y₁ τ ≠ 0) (t : e ∈ E) : τ e ∈ M.tag e ∩ J :=
  Classical.byContradiction fun h => m (Finset.prod_eq_zero t (indicator_of_notMem h _))

def exterior (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (P : V → PhasePoint) :=
  let Y₁ := fun i => path B L (P i)
  M.stamped (outside G l.rimᶜ).edgeFinset (M.window B (outside G l.rimᶜ) l.rimᶜ Y₁) Y₁

lemma lines_m (B : ExtendedBackground) (L : RoughSpatialField) (P : V → PhasePoint)
    (i : V) : Measurable (path B L (P i)) := (move_m B L).of_uncurry_right

lemma exterior_m (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (P : V → PhasePoint) : Measurable (M.exterior B L l P) := by
  have f : Family (fun _ : ℝ => fun i => path B L (P i)) :=
    fun i => (lines_m B L P i).comp measurable_snd
  exact M.stamped_m _ (f.window measurable_id) (lines_m B L P)

lemma by_ring (r : Splits M.tag G Finset.univ) (t : ∀ e, ShortTwo.Short L (M.tag e))
    (k : 4 ≤ M.C) (pd : 0 < d) (h : Wide l.arcs τ d)
    (b : P ∈ boxPhase R V)
    (m : M.stamped G.edgeFinset (M.strict B G (fun i => path B L (P i)))
        (fun i => path B L (P i)) τ ≠ 0) :
    ∃ n, octave d n ≤ 1 ∧
      M.stamped G.edgeFinset (M.strict B G (fun i => path B L (P i)))
        (fun i => path B L (P i)) τ ≤
        M.lap B L l R (octave d n) (Spread.skim l.rim P) (τ ∘ l.label) *
          M.exterior B L l P τ := by
  let Y₁ := fun i => path B L (P i)
  have ok (e) (j : e ∈ l.arcs) : τ e ∈ M.tag e ∩ M.strict B G Y₁ :=
    stamped_ok m (by rw [← off_eq l] at j;exact (Finset.mem_sdiff.mp j).1)
  obtain ⟨n,w,ht⟩ := l.band h pd (fun e j => (ok e j).2.1.1) k
  refine ⟨_,w,?_⟩
  have m₀ : Spread.skim l.rim P ∈ boxPhase R l.rim := fun i => b i.val
  have a (i j : l.rim) : |(τ ∘ l.label) i - (τ ∘ l.label) j| ≤ Local.localTime L.lip := by
    apply t (l.label i) _ (ok _ (l.in_arcs i)).1
    rw [r.arc l i j]
    exact (ok _ (l.in_arcs j)).1
  rw [lap,ite_eq_left ⟨m₀,ht,a⟩, ← arcs_prod M B L l P τ,stamped,
    ←Finset.prod_sdiff (off_sub G l.rimᶜ),off_eq l]
  refine mul_le_mul' (le_of_eq (Finset.prod_congr rfl fun e j =>
    indicator_of_mem (ok e j) _)) ?_
  exact Finset.prod_le_prod fun e _ => indicator_le_indicator_of_subset
    (inter_subset_inter_right _ (M.strict_off B G Y₁ l.rimᶜ)) bot_le _

end Model

end
end CoulombR12.ShortRank
