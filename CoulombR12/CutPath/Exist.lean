import CoulombR12.CutPath.Ring

/-! Every omitted tested pair supplies a path with a neighbouring edge at either cut. -/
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

lemma exists_line (size : (graphOf a₀).edgeSet.ncard ≤ N)
    (m : p ∈ (graphOf a₀).edgeSet)
    (missing : ∀ j ∈ internal a₀, label a₀.q j ≠ p) :
    ∃ d₀ : Line a₀ N, chord d₀ = p := by
  rw [graphOf,SimpleGraph.Subgraph.edgeSet_map] at m
  obtain ⟨e,h,rfl⟩ := m
  induction e using Sym2.inductionOn with
  | _ i l =>
    have u : a₀.J.Adj i l := h
    let x : a₀.J.verts := ⟨i,a₀.J.edge_vert u⟩
    let y : a₀.J.verts := ⟨l,a₀.J.edge_vert u.symm⟩
    have t : ¬a₀.q.tree.Adj i l := fun g =>
      missing ⟨_,g⟩ ((Seeds.inside_mem _).mpr h) rfl
    obtain ⟨d₀,a,b⟩ := build (x:=x) (y:=y) size u t
    refine ⟨d₀,?_⟩
    unfold chord vertex
    rw [a,b]
    rfl

lemma ne (h : i ≤ d₀.len) (g : l ≤ d₀.len) (r : i ≠ l) :
    vertex d₀ i ≠ vertex d₀ l := fun e => r (d₀.inj h g (ChordFlight.inj e))

lemma distinct : vertex d₀ 0 ≠ vertex d₀ d₀.len :=
  ne d₀ (Nat.zero_le _) le_rfl (by linarith [d₀.two])

lemma neighbour (h : i < d₀.len) :
    ∃ l < d₀.len, l+1 = i ∨ i+1 = l := by
  by_cases e : i = 0
  · exact ⟨1,by linarith [d₀.two],.inr (by omega)⟩
  exact ⟨i-1,by omega,.inl (by omega)⟩

end
end CoulombR12.CutPath
