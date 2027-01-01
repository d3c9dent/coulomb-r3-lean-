import CoulombR12.CutMarginal.Many

/-! The cost of a singled-out path pin applies to any compatible source histories. -/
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

open CutControl (reading mass)
def matchesAll (F : FlowData a σ) (a₀ : Route w H) (V : Fin n → Force σ)
    (X : Fin n → PhasePoint) (r : ℝ) (b : Space a₀) :=
  ∀ j : ↥(internal a₀), reading F a₀ V X j.val r (b.2 j)

lemma matchesAll_of (a : DataAt F a₀ P V v r b) :
    matchesAll F a₀ V (history P 0) r b := fun j =>
  CutControl.exact_read (g:=fun _ => b.2 j) a j.property rfl

variable (bd : CutWindow.Budget F w A n τ) (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (plain : ∀ j ∈ internal a₀, ¬tagged a₀.F a₀.q j ∧ ¬paired a₀.q j)
    (good : i < d₀.len) (rp : 0 < r) (qp : 0 < q)
    (allow : Allowed F a₀ V (edge d₀ i) q)
    (valid : ∀ h ∈ s₀, matchesAll F a₀ V (initial h) r (record h))
    (large : ∀ h ∈ s₀, Large ((record h).2 ⟨edge d₀ i,CutPath.mem d₀ good⟩) r q)
include bd vp vl plain good rp qp allow valid large
omit [StandardBorelSpace B] [MeasurableSpace B] in
theorem point (L : Volume.Shell a₀.q) (z : Twin) :
    Point (laws w cal A v L a₀.F) (edge d₀ i) (mass F N n τ r q)
      (row s₀ record initial d₀ r z) := by
  intro g T obs
  refine CutControl.charge (g:=g) (z:=z) rp bd vp vl plain good qp allow ?_ L
  intro u y
  obtain ⟨h,w,p,t,k⟩ := obs u y
  have d := large h w
  have e := valid h w
  rw [t] at d e
  simp only [Seeds.read,update_self] at d
  exact ⟨d,initial h,fun j m => e ⟨j,m⟩,k⟩

end
end CoulombR12.CutMarginal
