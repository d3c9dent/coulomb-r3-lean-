import CoulombR12.CutMarginal.Point

/-! Measurability of the displaced path readings on an arbitrary Borel source. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutMarginal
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
open CutPath (Line vertex chord edge)
open OtherLarge (tip foot)
open RootMove (Space recorded Chart DataAt)
open CutWindow (gap Close)
variable {X Y : Fin n → PhasePoint} {g g' : Ed a₀.q → RoughPin}
    {z : PhasePoint × PhasePoint} {f : Chart a₀} {s t c : ℝ} {i₀ l₀ : Fin n}
    {d₀ : Line a₀ N} {b : Space a₀}
open Returns.Chart (Twin)
open AnchorMeasure (allows amount amount_meas roots integrate)
open Interior (size size_center)
open CutControl (ends Fits Large Aligned Allowed)
variable {τ : ℝ} {L : Volume.Shell a₀.q} {A : Graph.Settings} {cal : Calibration F.base}
    {ν : Ed a₀.q → Measure RoughPin} [∀ j, SigmaFinite (ν j)]
    {j₂ : Ed a₀.q} {E : Set (Ed a₀.q → RoughPin)} {K : Set Twin} {M M₁ : ℝ≥0∞}
    {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {s₀ : Set B} {record : B → Space a₀} {initial : B → Fin n → PhasePoint}
open CutAverage (row)
open FirstEquality (power)
variable {C : ℝ≥0∞} {test : (Ed a₀.q → RoughPin) → Prop}
    (cn : (internal a₀).card ≤ N)
    (big : 1 ≤ C) (total : ∀ j ∈ internal a₀, ν j univ ≤ C)

omit [StandardBorelSpace B] in
lemma motion_meas (F : FlowData a σ) (U : Force σ) {t : B → ℝ} {x : B → PhasePoint}
    (mt : Measurable t) (mx : Measurable x) :
    Measurable fun h => U.go F.toDensity 0 (pin (t h)) (x h) := by
  have a : Continuous (fun p : ℝ × PhasePoint => pin p.1) := continuous_fst.max continuous_const
  exact (U.continuous_go F.toDensity continuous_const a continuous_snd).measurable.comp
    (mt.prodMk mx)

omit [StandardBorelSpace B] in
lemma matches_meas (F : FlowData a σ) (V : Fin n → Force σ)
    (mr : Measurable record) (mi : Measurable initial) (r : ℝ) :
    MeasurableSet {h | matchesAll F a₀ V (initial h) r (record h)} := by
  unfold matchesAll
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  have m := (measurable_pi_apply j).comp mr.snd
  exact (measurableSet_le measurable_const m.fst).inter
    ((measurableSet_le m.fst measurable_const).inter
      (measurableSet_le ((TreeVolume.pre_cont.snd.measurable.comp m).dist
        ((motion_meas F _ m.fst ((measurable_pi_apply _).comp mi)).sub
          (motion_meas F _ m.fst ((measurable_pi_apply _).comp mi)))) measurable_const))

omit [StandardBorelSpace B] in
lemma large_meas {u : B → RoughPin} (m : Measurable u) (r q : ℝ) :
    MeasurableSet {h | Large (u h) r q} :=
  measurableSet_le measurable_const (measurable_const.max
    (TreeVolume.pre_cont.snd.measurable.comp m).norm)

end
end CoulombR12.CutMarginal
