import CoulombR12.RootMove.Chart

/-! Recover the clock of the original root using only internal pin times, including locked roots. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RootMove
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

open Coordinates.Replay
def dates (a₀ : Route w H) (g : PinsAt a₀) (j : Ed a₀.q) :=
  if h : j ∈ internal a₀ then (g ⟨j,h⟩).1 else 0

lemma dates_meas (a₀ : Route w H) : Measurable (dates a₀) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases h : j ∈ internal a₀
  · simp only [dates,dite_eq_left h]
    exact (measurable_pi_apply _).fst
  simp only [dates,dite_eq_right h]
  exact measurable_const

def home (a₀ : Route w H) (g : PinsAt a₀) :=
  max (a₀.q.order.anchors (putTimes a₀.q (dates a₀ g)) 0 a₀.origin) 0

lemma home_meas (a₀ : Route w H) : Measurable (home a₀) :=
  ((FirstEquality.anchors_meas (q:=a₀.q) (u:=0) measurable_const a₀.origin).comp
    (dates_meas a₀)).max measurable_const

abbrev recorded (a₀ : Route w H) (v₁ : Times a₀.q) (y₁ : Phases (Ed a₀.q) × PhasePoint) :=
  read (internal a₀) (pack v₁ y₁)

variable {k b : ℕ} {M Z D ε β : ℝ} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base}
    (real : Realizes F w cal A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode false
      v₁ 0 a₀.F a₀.S P)
    (rel : Seeds.reads (Seat.zero a₀) P v₁ (boxScaleP0 n v) y₁)

include real in
lemma home_eq (y : Phases (Ed a₀.q) × PhasePoint) :
    home a₀ (recorded a₀ v₁ y).2 =
      (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S).L.anchor a₀.origin := by
  have r := real.pay.1.tree
  obtain ⟨_,_,_,_,g⟩ := real.pay
  rw [Layout.anchor,r.root_time (r.root_iff.mpr a₀.isRoot)]
  apply congrArg (fun u : ℝ => max u 0)
  change a₀.q.order.anchors _ 0 _ = a₀.q.order.anchors (putTimes a₀.q v₁) 0 a₀.origin
  unfold Order.anchors setRoot
  cases eq : lock a₀.q.order.blank a₀.q.order.R a₀.q.order.moves a₀.origin with
  | none => rfl
  | some e =>
    have b := a₀.lock.2.2 _ a₀.stay _ eq
    obtain ⟨x,z,rfl,p⟩ := g.gen.record.full.edge eq
    let i : Ed a₀.q := ⟨s(x,z),SimpleGraph.edgeSet_mono a₀.sub (a₀.sound.blank.adj p)⟩
    have m := (Seeds.inside_mem i).mpr b
    apply congrArg pin
    change putTimes _ _ (label a₀.q i) = putTimes _ _ (label a₀.q i)
    rw [put_eq,put_eq,dates,dite_eq_left m]
    rfl

include real rel in
lemma at_root :
    let y := recorded a₀ v₁ y₁
    home a₀ y.2 ∈ Icc 0 P.t₁ ∧ y.1 = history P (home a₀ y.2) a₀.origin.val := by
  dsimp only
  rw [home_eq real]
  exact ⟨⟨le_max_right ..,real.fits _⟩,rel.root⟩

end
end CoulombR12.RootMove
