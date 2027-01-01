import CoulombR12.TwoLayout.Gap

/-! Retain both generating circuits and use the uncontracted clock to witness common local windows. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoLayout
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
variable {n k : ℕ} {a σ E H d μ M Q R δ t ℓ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G B D : SimpleGraph V} {x y i j : V} {e : Sym2 V}
    {u : V → Fin n} {L : V → ℝ → PhasePoint}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {h : History F w A n μ}
    {b : Deck B I E} {Z : V → PhasePoint} {τ : Sym2 V → ℝ}

open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select)
variable {U : Full n} {r : Route w U}
    {p₀ : Seat r} {c : Pick r} {m : Mount r}

lemma in_graph (p₀ : Seat r) (c : Pick r) (i : Fin 2) :
    (graph p₀ c).Adj (tips (c i)).1 (tips (c i)).2 :=
  SimpleGraph.mem_edgeFinset.mp ((positions p₀ c).mem (.inr i))

def basis (p₀ : Seat r) (c : Pick r) : TwoCover.Basis (graph p₀ c) where
  D := twig r.q r.J
  forest := r.twigs.isAcyclic
  x := (tips (c 0)).1
  y := (tips (c 0)).2
  u := (tips (c 1)).1
  v := (tips (c 1)).2
  p := treePath _ r.twigs _ _
  q := treePath _ r.twigs _ _
  sub := span_tree p₀ c
  first := in_graph p₀ c 0
  second := in_graph p₀ c 1
  other := by
    intro i j a b
    obtain ⟨l,h⟩ := (positions p₀ c).pick
      (SimpleGraph.mem_edgeFinset.mpr (show s(i,j) ∈ (graph p₀ c).edgeSet from a))
    cases l with
    | inl e =>
      have u : (positions p₀ c).edge (.inl e) ∈ (twig r.q r.J).edgeSet :=
        (actualLayout p₀).edge_mem _
      rw [h] at u
      exact (b u).elim
    | inr e =>
      fin_cases e
      · exact .inl h.symm
      exact .inr h.symm

def Local (F : FlowData a σ) (c : Pick r) (t₀ : Pins.Times n) :=
  (∀ e ∈ (Seeds.graphOf r).edgeSet, t₀ e ∈ Kick.span (Monitor.clock F)) ∧
  ∀ i, spread r t₀ (tips (c i)) ≤ TwoCover.radius F

lemma Local.common {t₀ : Pins.Times n} (l : Local F c t₀)
    (p₀ : Seat r) {B : SimpleGraph r.J.verts} {τ : Sym2 r.J.verts → ℝ}
    (eq : ∀ e ∈ B.edgeFinset, τ e = localTime r t₀ e) :
    TwoCover.Small F (graph p₀ c) B τ := by
  have w (i : Fin 2) : TwoCover.Near F (localTime r t₀) (cycle c i) :=
    fun _ u _ v => (exceeds u v).trans (l.2 i)
  refine ⟨basis p₀ c,localTime r t₀,eq,?_,?_,?_⟩
  · intro e b
    obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
    have m : r.J.coe.Adj x y := original p₀ c (SimpleGraph.mem_edgeFinset.mp b)
    exact l.1 _ (show (r.J.map U.hom).Adj (code r x) (code r y) from ⟨_,_,m,rfl,rfl⟩)
  · have f := w 0
    rw [cycle,arc,ring_mk] at f
    exact f
  have f := w 1
  rw [cycle,arc,ring_mk] at f
  exact f

lemma Local.free {z : TwoWeights.omitted r → ℝ} {t : TreeVolume.Times r.q}
    (l : Local F c (Specification.stitch r.q (t,z)))
    (p₀ : Seat r) {p : Core r.q r.J → RoughPin}
    (e : ∀ i, clocks p i = t i.val) :
    TwoCover.Small F (graph p₀ c) (graph p₀ c)
      ((positions p₀ c).allTimes (clocks p) (chosen c z)) := by
  apply l.common
  intro j m
  obtain ⟨i,rfl⟩ := (positions p₀ c).pick m
  rw [times p₀ c z t e]
  exact (positions p₀ c).fill_edge ..

end
end CoulombR12.TwoLayout
