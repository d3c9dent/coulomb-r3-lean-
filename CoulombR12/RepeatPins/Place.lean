import CoulombR12.RepeatPins.Point

/-! Locating the last free edge and checking both launch tests on a tree of at most three edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)
open Primitive (full high)
open TreeVolume (Ed label)
variable {u z : Fin n} {C₀ : ℝ} {J : Full n} {l : ℕ} {y₁ r₁ : H.verts}
open TreeVolume hiding tagged
open Measured (times points)
open PinMoment (pin)
open RepeatTree (Test Alone Floor)
open Primitive (Signal Accurate)
open CommonPath (Fits)
open Unforced (grain)
open Comparison (Facts)
open Volume (tagged paired)
variable {j₀ j₁ : Ed a₀.q} {z₁ p₀ : PhasePoint} {o : Bool} {L₁ : Volume.Shell a₀.q}
    {g₁ : Ed a₀.q → RoughPin} {J₁ : Set PhasePoint}
    {x₀ y₀ z₀ : H.verts} {q₀ : RoughPin}
    (r₀ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    (dat : Measured.Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L₁ (times g₁) (points g₁ z₁) B hn hc)
    (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (ok : MixedPins.room w cal A n)
    (low : ∀ j, -A.Tbar ≤ (g₁ j).1)
    (facts : Facts cal w A B) (acc : Accurate full F w A B)
    (ray : Rays.Ready F cal w A Λ M C n)
    (off : Interior.marks a₀ = ∅)

structure Place (a₀ : Specification.Route w H) (x y r z : H.verts)
    (j₀ j₁ : Ed a₀.q) (l : ℕ) : Prop where
  left : x ∈ a₀.J.verts
  right : y ∈ a₀.J.verts
  one : s(x.val,y.val) ∈ (graphOf a₀).edgeSet
  two : s(x.val,r.val) ∈ (graphOf a₀).edgeSet
  diff : y.val ≠ r.val
  held : j₀ ∈ internal a₀
  spec : label a₀.q j₀ = s(x.val,r.val)
  last : VelocityPath.Last a₀ x y z j₁ l

lemma on_graph (m : j₁ ∈ internal a₀) : label a₀.q j₁ ∈ (graphOf a₀).edgeSet := by
  rw [graphOf,SimpleGraph.Subgraph.edgeSet_map]
  exact ⟨j₁.val,(Seeds.inside_mem j₁).mp m,rfl⟩

lemma vertex (m : x₀ ∈ a₀.J.verts) : x₀.val ∈ (graphOf a₀).verts := ⟨x₀,m,rfl⟩

lemma different (p : s(i,j) ∈ J.edgeSet) : i ≠ j :=
  (J.adj_sub (show J.Adj i j from p)).ne

variable (site : Place a₀ x₀ y₀ r₁ z₀ j₀ j₁ l)
include site

lemma Place.name : label a₀.q j₁ = s(z₀.val,y₀.val) := by
  rw [label,site.last.2.1];rfl

lemma Place.ne : j₀ ≠ j₁ := by
  intro a
  have q : s(x₀.val,r₁.val) = s(z₀.val,y₀.val) :=
    site.spec.symm.trans ((congrArg (label a₀.q) a).trans site.name)
  rcases Sym2.eq_iff.mp q with e|e
  · exact site.diff e.2.symm
  exact different site.one e.1

lemma Place.end_edge : s(y₀.val,z₀.val) ∈ (graphOf a₀).edgeSet := by
  rw [Sym2.eq_swap,←site.name]
  exact on_graph site.last.1

lemma Place.strict (t : Test F A hn hc (graphOf a₀) x₀ y₀ r₁)
    (h : Stopped F w A D Z Λ w₀ hn hc x) :
    Monitor.tree (· < ·) F A (labels hn hc) x₀ B.t₁ ∧
      Monitor.tree (· < ·) F A (labels hn hc) z₀ B.t₁ :=
  let a := RepeatTree.home site.two
  ⟨RepeatTree.strict h a (by norm_num) t.1 t.2.1,
    RepeatTree.strict h ((a.more site.one).more site.end_edge) (by norm_num) t.1 t.2.1⟩

end
end CoulombR12.RepeatPins
