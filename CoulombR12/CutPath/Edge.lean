import CoulombR12.CutPath.Line

/-! Index the distinct retained edges and both orientations on the path. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open Interior (innerLaw)
open Specification (Route Seat)
open TreeVolume (project pack pre)
open Returns (Force growth growth_pos growth_one)
open CoreForce (Follows)
open KeplerVolume (clock)
open DoubleVisit (ValidPin)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move Force.go
variable {a σ d v r q B : ℝ} {w : Coordinates.Range} {F : FlowData a σ} {n : ℕ}
    {H : Full n} {a₀ : Route w H} {P : GroupSystem n} {V : Fin n → Force σ}
    {x₀ y₀ : H.verts} {j : Ed a₀.q}
    {v₁ : Times a₀.q} {y₁ : Phases (Ed a₀.q) × PhasePoint}
open Restoration (linkAt no_repeat)
open WindowTest (Ring)
open VelocityTest (code)
variable {N i l m : ℕ} {p : Sym2 (Fin n)} {u x y : a₀.J.verts} {a₁ : Ed a₀.q}

variable (d₀ : Line a₀ N)

def edge (d₀ : Line a₀ N) (i : ℕ) : Ed a₀.q :=
  if h : i < d₀.len then ⟨s((d₀.f i).val,(d₀.f (i+1)).val),d₀.adj i h⟩ else
    ⟨s((d₀.f 0).val,(d₀.f 1).val),d₀.adj 0 (by linarith [d₀.two])⟩

lemma ends (h : i < d₀.len) :
    (edge d₀ i).val = s((d₀.f i).val,(d₀.f (i+1)).val) := by
  simp only [edge,dite_eq_left h]

lemma label_eq (h : i < d₀.len) :
    label a₀.q (edge d₀ i) = s(vertex d₀ i,vertex d₀ (i+1)) := by
  rw [label,ends d₀ h]
  rfl

lemma joined (h : i < d₀.len) : a₀.J.coe.Adj (d₀.f i) (d₀.f (i+1)) :=
  a₀.held.internal (d₀.f i).property (d₀.f (i+1)).property (d₀.adj i h)

lemma mem (h : i < d₀.len) : edge d₀ i ∈ internal a₀ := by
  rw [Seeds.inside_mem,ends d₀ h]
  exact joined d₀ h

lemma unique (h : i < d₀.len) (g : l < d₀.len) (e : edge d₀ i = edge d₀ l) : i = l := by
  have a : InjOn (vertex d₀) (Iic d₀.len) :=
    fun _ p _ q u => d₀.inj p q (ChordFlight.inj u)
  have y := congrArg (label a₀.q) e
  rw [label_eq d₀ h,label_eq d₀ g] at y
  exact no_repeat a (Finset.mem_range.mpr h) (Finset.mem_range.mpr g) y

lemma different (j : Ed a₀.q) : label a₀.q j ≠ chord d₀ := by
  intro e
  have a := ChordFlight.restore_name (x₀:=d₀.f 0) (y₀:=d₀.f d₀.len) e
  exact d₀.missing (show s((d₀.f 0).val,(d₀.f d₀.len).val) ∈ a₀.q.tree.edgeSet by
    rw [←a]; exact j.property)

end
end CoulombR12.CutPath
