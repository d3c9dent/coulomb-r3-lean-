import CoulombR12.TwoCover.Family

/-! Two retained tree paths supply the common-label criterion, including their chords. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoCover
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open TreeVolume
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords hiding Model Scene
open TwoChords.CoreGraph SimpleGraph Section2.Sync
open TwoChords.Residence (base thin thick Moves)
open CoulombR3.Section4.Marginal (Free)
open VelocityTest Reduction
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open CoulombR12.ShortRank (Model Scene)
open CoulombR12.PairKernel (Admit Conclusion Regime Dyadic Speed Tight)
open CoulombR12.TwoIntegral hiding Scales
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E C K H D Z M μ Q R d t W N : ℝ}
    {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {X Y : ℝ → PhasePoint} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {V : Type} [Fintype V] [DecidableEq V] {G B : SimpleGraph V}
    {S : Finset V} {i j x y z : V} {u : V → Fin n}
    {L : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ} {e f : Sym2 V}
    {J : V → PhasePoint} {gain : Bool}
variable {P₁ P₂ : Finset (Sym2 V)} {b : TwoIntegral.Scales V E} {s : ℝ}
    {f : Integrand V} {J₀ : Anchor.Pair} {l : G.Walk x x}

def support {i j : V} (p : B.Walk i j) := insert s(i,j) p.edges.toFinset

lemma reverse {i j : V} (p : B.Walk i j) : support p.reverse = support p := by
  simp only [support,Walk.edges_reverse,List.toFinset_reverse,Sym2.eq_swap (a:=j) (b:=i)]

/-- The two generating circuits in the full graph, before contracting a fixed edge. -/
structure Basis (G : SimpleGraph V) where
  D : SimpleGraph V
  forest : D.IsAcyclic
  x : V
  y : V
  u : V
  v : V
  p : D.Walk x y
  q : D.Walk u v
  sub : D ≤ G
  first : G.Adj x y
  second : G.Adj u v
  other : ∀ i j, G.Adj i j → ¬D.Adj i j → s(i,j) = s(x,y) ∨ s(i,j) = s(u,v)

lemma subset {i j : V} (p : B.Walk i j) (s : B ≤ G) (m : G.Adj i j) :
    support p ⊆ G.edgeFinset := by
  intro e v
  exact SimpleGraph.mem_edgeFinset.mpr ((Finset.mem_insert.mp v).elim
    (fun h => h.symm ▸ (show s(i,j) ∈ G.edgeSet from m)) fun h =>
      edgeSet_mono s (p.edges_subset_edgeSet (List.mem_toFinset.mp h)))

def Flat (L : Sym2 V → Set ℝ) (X : Finset (Sym2 V)) :=
  ∀ e ∈ X, ∀ f ∈ X, L e = L f

lemma route {L : Sym2 V → Set ℝ} {i j : V}
    (p : B.Walk i j) (m : Flat L (support p)) (r : s(x,y) = s(i,j)) :
    ∃ a : B.Walk x y, ∀ e ∈ a.edges, L e = L s(x,y) := by
  have h (z : B.Walk x y) (q : support z = support p) :
      ∀ e ∈ z.edges, L e = L s(x,y) := by
    rw [←q] at m
    exact fun e u => m _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr u)) _
      (Finset.mem_insert_self ..)
  rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨p,h p rfl⟩
  exact ⟨p.reverse,h _ (reverse p)⟩

theorem splits (d : Basis G) {L : Sym2 V → Set ℝ}
    (m : Flat L (support d.p)) (n : Flat L (support d.q)) :
    CoverCuts.Splits L G Finset.univ := by
  refine CoverCuts.Assigned.splits (D:=d.D) (CoverCuts.assigned_of_chords ?_) d.forest
  intro i j v k
  exact (d.other i j v k).elim (route d.p m) (route d.q n)

end
end CoulombR12.TwoCover
