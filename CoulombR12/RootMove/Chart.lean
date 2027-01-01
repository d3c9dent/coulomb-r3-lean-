import CoulombR12.SingleCycle.Retain

/-! Measurable root coordinates preserving phase volume conditionally on all recorded tree pins. -/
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

abbrev PinsAt (a₀ : Route w H) := ↥(internal a₀) → RoughPin
abbrev Space (a₀ : Route w H) := Seeds.Inner (internal a₀)

structure Chart (a₀ : Route w H) where
  run : Space a₀ → PhasePoint
  known : Measurable run
  preserves : ∀ g : PinsAt a₀, MeasurePreserving (fun p => run (p,g)) volume volume

def root (a₀ : Route w H) : Chart a₀ :=
  ⟨Prod.fst,measurable_fst,fun _ => MeasurePreserving.id volume⟩

variable (f : Chart a₀)
def reset (f : Chart a₀) (y : Space a₀) : Space a₀ := (f.run y,y.2)

lemma reset_known : Measurable (reset f) := f.known.prodMk measurable_snd

lemma invariant (ν : Ed a₀.q → Measure RoughPin) [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (reset f) (innerLaw ν (internal a₀)) (innerLaw ν (internal a₀)) := by
  let μ := Measure.pi fun j : ↥(internal a₀) => ν j.val
  have m : Measurable (fun p : PinsAt a₀ × PhasePoint => f.run (p.2,p.1)) :=
    f.known.comp measurable_swap
  exact Measure.measurePreserving_swap.comp (((MeasurePreserving.id μ).skew_product
    (g:=fun g p => f.run (p,g)) m (Eventually.of_forall fun g => (f.preserves g).map_eq)).comp
      Measure.measurePreserving_swap)

def choose (h : ℕ → Chart a₀) (i : PinsAt a₀ → ℕ) (m : Measurable i) : Chart a₀ where
  run y := (h (i y.2)).run y
  known := by
    have g : Measurable (fun x : Space a₀ × ℕ => (h x.2).run x.1) :=
      measurable_from_prod_countable_left (fun j => (h j).known)
    exact g.comp (measurable_id.prodMk (m.comp measurable_snd))
  preserves g := (h (i g)).preserves g

def shift (f : Chart a₀) (z : PinsAt a₀ → PhasePoint) (m : Measurable z) : Chart a₀ where
  run y := f.run y + z y.2
  known := f.known.add (m.comp measurable_snd)
  preserves g := ((measurePreserving_add_right volume (z g).1).prod
    (measurePreserving_add_right volume (z g).2)).comp (f.preserves g)

def advance (f : Chart a₀) (F : FlowData a σ) (U : Force σ)
    (s t : PinsAt a₀ → ℝ) (ms : Measurable s) (mt : Measurable t)
    (hs : ∀ g, s g ∈ Icc 0 σ) (ht : ∀ g, t g ∈ Icc 0 σ) : Chart a₀ where
  run y := U.go F.toDensity (s y.2) (t y.2) (f.run y)
  known := by
    have h : Continuous fun v : ℝ × ℝ × PhasePoint => U.go F.toDensity v.1 v.2.1 v.2.2 :=
      U.continuous_go F.toDensity continuous_fst continuous_snd.fst continuous_snd.snd
    exact h.measurable.comp ((ms.comp measurable_snd).prodMk
      ((mt.comp measurable_snd).prodMk f.known))
  preserves g := (U.preserves F.toDensity (hs g) (ht g)).comp (f.preserves g)

end
end CoulombR12.RootMove
