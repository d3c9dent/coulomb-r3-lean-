import CoulombR12.CutAverage.Ball

/-! Root-volume estimate from the volume-preserving path chart for each fixed pin configuration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutAverage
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
    {E : Set (Space a₀)} {K : Set Twin} {M M₁ : ℝ≥0∞}
    {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {s₀ : Set B} {record : B → Space a₀} {initial : B → Fin n → PhasePoint}

def row (s₀ : Set B) (record : B → Space a₀)
    (initial : B → Fin n → PhasePoint) (d₀ : Line a₀ N) (r : ℝ)
    (z : Twin) (g : Ed a₀.q → RoughPin) :=
  ∃ h ∈ s₀, ∃ u, record h = read (internal a₀) (g,u) ∧ dist z (ends d₀ (initial h)) ≤ r

def price (F : FlowData a σ) (N : ℕ) (r : ℝ) :=
  size ((RootMove.step F (N+1)+1)*r)

variable (control : ∀ h ∈ s₀,
    dist (f.run (record h)) (initial h (vertex d₀ 0)) ≤ RootMove.step F (N+1)*r)
    (me : MeasurableSet E) (inside : ∀ y ∈ E,
      ∃ h ∈ s₀, record h = y ∧ dist z (ends d₀ (initial h)) ≤ r)

include control inside
omit [StandardBorelSpace B] [MeasurableSpace B] in
lemma amount_le (g : Ed a₀.q → RoughPin) :
    amount (internal a₀) E g ≤ price F N r := by
  have m := f.preserves (fun j => g j.val)
  unfold AnchorMeasure.amount price
  let T := closedBall z.1 ((RootMove.step F (N+1)+1)*r)
  rw [←size_center z.1]
  refine le_trans (measure_mono ?_) (m.measure_preimage_le T)
  intro u e
  obtain ⟨h,w,x,k⟩ := inside (read (internal a₀) (g,u)) e
  have j := control h w
  rw [x] at j
  rw [Prod.dist_eq] at k
  change dist (f.run (read (internal a₀) (g,u))) z.1 ≤ (RootMove.step F (N+1)+1)*r
  apply (dist_triangle_right _ _ (initial h (vertex d₀ 0))).trans
  rw [add_mul,one_mul]
  exact add_le_add j ((max_le_iff.mp k).1)

include me in
omit [StandardBorelSpace B] [MeasurableSpace B] in
lemma inner (adm : allows ν (internal a₀) 0 M (row s₀ record initial d₀ r z)) :
    innerLaw ν (internal a₀) E ≤ price F N r*M := by
  rw [integrate me]
  apply adm.bound (amount_meas me) (amount_le control inside)
  intro g h
  obtain ⟨u,e⟩ := nonempty_of_measure_ne_zero h
  obtain ⟨x,t,y,b⟩ := inside _ e
  exact ⟨x,t,u,y,b⟩

end
end CoulombR12.CutAverage
