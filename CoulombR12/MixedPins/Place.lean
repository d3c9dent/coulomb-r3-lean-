import CoulombR12.MixedPins.Bridge
import CoulombR12.Inflate.Ordinary

/-! Identify the outward edge variables with the non-root vertices of the comparison tree. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open Measured (Ready Live saving)
open Successive (rank Exterior list low)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

variable (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (pr : Proper q₀.order)
    {s₀ S : Finset (Ed q₀)} {Y₁ : Set (Ed q₀ → RoughPin)} {p₀ : Ed q₀ → RoughPin}
    {f : (Ed q₀ → RoughPin) → ℝ≥0∞} {c₁ : ℝ≥0∞}
    {wt : Ed q₀ → (Ed q₀ → RoughPin) → ℝ≥0∞}
    (home : q₀.order.z root = root) (away : Away α root)
    (vis : ∀ g ∈ Y₁, Live F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L S g z₁)
    (scope : Exterior (list q₀ U S) (low q₀ U S) m)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ} {U₁ : B₁.Pulses C n}
    {g₁ g₂ : Ed q₀ → RoughPin}
open Measured (times points anchor Data)

structure Placed (B₁ : CoulombR12.Route.Frame H.verts a σ) (q₀ : Branch H)
    (root : H.verts) : Prop where
  graph : B₁.G = q₀.tree
  start : B₁.root = root

variable (loc : Placed B₁ q₀ root)

include loc away in
lemma Placed.branch (j : Ed q₀) : B₁.edge (α.father j) (α.child j) := by
  have adj : B₁.G.Adj (α.father j) (α.child j) := loc.graph.symm ▸ (Successive.down away j).1
  refine (ForceTree.outward (b:=B₁) adj).resolve_right fun h => ?_
  have v := B₁.increasing h
  rw [CoulombR12.Route.Frame.depth,CoulombR12.Route.Frame.depth,loc.graph,loc.start] at v
  have := away j
  omega

include loc away in
lemma Placed.inj : Injective α.child := by
  intro j l h
  have a := loc.branch away j
  rw [h] at a
  obtain ⟨t,x⟩ := a
  obtain ⟨s,y⟩ := loc.branch away l
  apply Subtype.ext
  rw [α.names j,α.names l,h,x.symm,y.symm]

include loc away in
lemma Placed.ordered {j l : Ed q₀} (h : rank α root U j ≤ rank α root U l) :
    B₁.depth (α.child j) ≤ B₁.depth (α.child l) := by
  rw [← B₁.increasing (loc.branch away j),← B₁.increasing (loc.branch away l)]
  simp only [CoulombR12.Route.Frame.depth,loc.graph,loc.start]
  unfold rank at h
  split_ifs at h <;> omega

include loc away in
lemma Placed.all {x y : H.verts} (h : B₁.edge x y) :
    ∃ j, α.father j = x ∧ α.child j = y := by
  obtain ⟨t,rfl⟩ := h
  have h := treeParent_spec B₁.G B₁.tree B₁.root y t
  generalize treeParent B₁.G B₁.tree B₁.root y t = x at h ⊢
  rw [loc.graph,loc.start] at h
  let j : Ed q₀ := ⟨s(y,x),h.1⟩
  refine ⟨j,?_⟩
  rcases Sym2.eq_iff.mp (show s(y,x) = _ from α.names j) with a|a
  · exact ⟨a.2.symm,a.1.symm⟩
  have r := away j
  rw [←a.1,←a.2] at r
  omega

end
end CoulombR12.MixedPins
